import LQG.SpinFoam.RepairMagneticHilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual radial minimal-K Green weighted frame estimate of CP18.
Original g(R)=coth R−1; g(R)sinh²R=e^(−R)sinh R. The direct
Cartan magnetic transfer includes all n+1 magnetic entries. -/
namespace LQG.SpinFoam.Magnetic
open Finset MeasureTheory Set Real
noncomputable section

def greenNumerator (γ : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  Real.exp (-R)*Real.sinh R * magneticHS γ (R/2) n^2

lemma green_factor (R : ℝ) :
    Real.exp (-R)*Real.sinh R=(1-Real.exp (-2*R))/2 := by
  rw [Real.sinh_eq]
  have e : Real.exp (-R)*Real.exp R=1 := by rw [←Real.exp_add]; simp
  have e' : Real.exp (-R)*Real.exp (-R)=Real.exp (-2*R) := by rw [←Real.exp_add]; congr 1; ring
  linear_combination (1/2:ℝ)*e-(1/2:ℝ)*e'

lemma green_factor_le {R : ℝ} (hR : 0<R) :
    0≤Real.exp (-R)*Real.sinh R ∧
    Real.exp (-R)*Real.sinh R≤R ∧ Real.exp (-R)*Real.sinh R≤1/2 := by
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr hR).le,?_⟩
  rw [green_factor]
  exact ⟨by linarith [Real.add_one_le_exp (-2*R)],by linarith [Real.exp_pos (-2*R)]⟩

lemma separation_ge_R_sq {R : ℝ} (hR : 0<R) :
    R^2≤separation (R/2) := by
  rw [separation_sinh]
  have hs : R/2≤Real.sinh (R/2) := Real.self_le_sinh_iff.mpr (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤Real.sinh (R/2)+R/2 by positivity)]

lemma green_nonneg (γ : ℝ) (n : ℕ) {R : ℝ} (hR : 0<R) :
    0≤greenNumerator γ n R := by
  unfold greenNumerator
  exact mul_nonneg (green_factor_le hR).1 (sq_nonneg _)

lemma green_le_dim (γ : ℝ) (n : ℕ) {R : ℝ} (hR : 0<R) :
    greenNumerator γ n R≤((n:ℝ)+1)*R := by
  unfold greenNumerator
  rw [mul_comm]
  exact mul_le_mul ((magneticHS_sq_le_trace γ (R/2) n).trans
    (magneticTraceNorm_le_dim γ (R/2) n)) (green_factor_le hR).2.1
    (green_factor_le hR).1 (by positivity)

lemma green_le_inv (γ : ℝ) {n : ℕ} (hn : 2≤n) {R : ℝ} (hR : 0<R) :
    greenNumerator γ n R≤16/R := by
  have hsep : 0<separation (R/2) := lt_of_lt_of_le (sq_pos_of_pos hR) (separation_ge_R_sq hR)
  have ht := (magneticHS_sq_le_trace γ (R/2) n).trans (nuclear_away_identity γ (R/2) hn hsep)
  unfold greenNumerator
  apply (mul_le_mul (green_factor_le hR).2.1 ht (sq_nonneg _) hR.le).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR)
    (separation_ge_R_sq hR)) hR.le).trans_eq
  field_simp

lemma separation_far {R : ℝ} (hR : 1≤R) :
    Real.exp R/4 ≤ separation (R/2) := by
  unfold separation
  rw [show 2*(R/2)=R by ring,Real.cosh_eq,Real.exp_neg]
  have hE : 0<Real.exp R := Real.exp_pos _
  have h2 : 2≤Real.exp R := by linarith [Real.add_one_le_exp R]
  field_simp [hE.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤Real.exp R by positivity),
    sq_nonneg (Real.exp R-2)]

lemma green_far (γ : ℝ) {n : ℕ} (hn : 2≤n) {R : ℝ} (hR : 1≤R) :
    greenNumerator γ n R≤32*Real.exp (-R) := by
  have hR' : 0<R := by linarith
  have hsep : 0<separation (R/2) := (div_pos (Real.exp_pos _) (by norm_num)).trans_le (separation_far hR)
  have ht := (magneticHS_sq_le_trace γ (R/2) n).trans (nuclear_away_identity γ (R/2) hn hsep)
  unfold greenNumerator
  apply (mul_le_mul (green_factor_le hR').2.2 ht (sq_nonneg _) (by norm_num)).trans
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) (div_pos (Real.exp_pos _) (by norm_num))
      (separation_far hR)) (by norm_num : 0≤(1:ℝ)/2)).trans_eq
  rw [Real.exp_neg]
  field_simp <;> norm_num

lemma hs_sq_measurable (γ : ℝ) (n : ℕ) :
    Measurable (fun R : ℝ=>magneticHS γ (R/2) n^2) := by
  simp_rw [magneticHS_sq]
  apply Finset.measurable_sum
  intro k _
  have hm : Measurable (fun p : ℝ×ℝ=> magIntegrand γ (p.1/2) n k p.2) := by
    unfold magIntegrand weight separation length productSize
    fun_prop
  have hi : Measurable (fun R : ℝ=>∫ t in Ioi (0:ℝ),magIntegrand γ (R/2) n k t) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
  unfold magneticTransfer
  exact (measurable_const.mul hi).norm.pow_const _

lemma green_measurable (γ : ℝ) (n : ℕ) : Measurable (greenNumerator γ n) := by
  unfold greenNumerator
  have h : Measurable (fun R : ℝ=>Real.exp (-R)*Real.sinh R) := by fun_prop
  exact h.mul (hs_sq_measurable γ n)

/-- Original Green weight minimal-K carrier integral, n>=2. The
split at 1/d instead of 1/sqrt(d) only weakens the harmless constant. -/
theorem actual_green_radial_bound (γ : ℝ) {n : ℕ} (hn : 2≤n) :
    IntegrableOn (greenNumerator γ n) (Ioi 0) ∧
    (∫ R in Ioi (0:ℝ),greenNumerator γ n R)≤ 33+16*Real.log ((n:ℝ)+1) := by
  let d : ℝ := (n:ℝ)+1
  let a : ℝ := 1/d
  have hd : 1≤d := by dsimp [d]; linarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a≤1 := (div_le_one (by linarith)).mpr hd
  have iA : IntegrableOn (fun R : ℝ=>d*R) (Ioc 0 a) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnA : IntegrableOn (greenNumerator γ n) (Ioc 0 a) := by
    apply iA.mono' (green_measurable γ n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with R hR
    rw [Real.norm_of_nonneg (green_nonneg γ n hR.1)]
    exact green_le_dim γ n hR.1
  have ii : IntegrableOn (fun R : ℝ=>16/R) (Ioc a 1) := by
    have hcont : ContinuousOn (fun R : ℝ=>16/R) (Icc a 1) :=
      continuousOn_const.div continuousOn_id (fun x hx => (lt_of_lt_of_le ha hx.1).ne')
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (greenNumerator γ n) (Ioc a 1) := by
    apply ii.mono' (green_measurable γ n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with R hR
    have hR' : 0<R := ha.trans hR.1
    rw [Real.norm_of_nonneg (green_nonneg γ n hR')]
    exact green_le_inv γ hn hR'
  have ifar : IntegrableOn (fun R : ℝ=>32*Real.exp (-R)) (Ioi 1) := (integrableOn_exp_neg_Ioi 1).const_mul 32
  have hf : IntegrableOn (greenNumerator γ n) (Ioi 1) := by
    apply ifar.mono' (green_measurable γ n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with R hR
    have hR' : 0<R := zero_lt_one.trans hR
    rw [Real.norm_of_nonneg (green_nonneg γ n hR')]
    exact green_far γ hn hR.le
  have hnlo : IntegrableOn (greenNumerator γ n) (Ioc 0 1) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le ha1]
    exact hnA.union hi
  refine ⟨?_,?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hnlo.union hf
  have A : (∫ R in Ioc (0:ℝ) a,greenNumerator γ n R)≤1 := by
    calc
      _ ≤ ∫ R in Ioc (0:ℝ) a,d*R := by
        apply setIntegral_mono_on hnA iA measurableSet_Ioc
        exact fun R hR=>green_le_dim γ n hR.1
      _ = d*a^2/2 := by
        rw [← intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,integral_id]
        simp
        ring
      _ ≤ 1 := by
        dsimp [a]
        field_simp
        nlinarith
  have B : (∫ R in Ioc a 1,greenNumerator γ n R)≤16*Real.log d := by
    calc
      _ ≤ ∫ R in Ioc a 1,16/R := by
        apply setIntegral_mono_on hi ii measurableSet_Ioc
        exact fun R hR=>green_le_inv γ hn (ha.trans hR.1)
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← intervalIntegral.integral_of_le ha1,intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha zero_lt_one]
        simp [a]
  have F : (∫ R in Ioi (1:ℝ),greenNumerator γ n R)≤32 := by
    calc
      _ ≤ ∫ R in Ioi (1:ℝ),32*Real.exp (-R) := by
        apply setIntegral_mono_on hf ifar measurableSet_Ioi
        exact fun R hR=>green_far γ hn hR.le
      _ ≤ _ := by
        rw [integral_const_mul,integral_exp_neg_Ioi]
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ)≤0)]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hnlo hf,← Set.Ioc_union_Ioc_eq_Ioc ha.le ha1,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hnA hi]
  dsimp [d] at B
  linarith

#print axioms green_le_inv
#print axioms green_far
#print axioms actual_green_radial_bound
end
end LQG.SpinFoam.Magnetic
