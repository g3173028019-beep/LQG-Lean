import LQG.Phenomenology.GowdyOriginalInteractionFactorRepair
import LQG.Phenomenology.GowdyOriginalTriadTailRepair

/-! The original all-mode Scheme-A Gowdy V=G*SG form on its actual
volume×Fock energy graph. The regularized B_n and the positive H₀
occupation factors are explicit and their weighted estimate is derived
from the original semilattice; no boundedness of H_int H₀ is assumed. -/
namespace LQG.Phenomenology.GowdyOriginalVolumeFockFormRepair
open GowdyOriginalFockRepair
open GowdyOriginalInteractionFactorRepair (RowFock interactionFactor interactionFactor_pairing
  interactionFactor_selfadjoint inner_real_weights annVec creVec)
open GowdyOriginalTriadTailRepair (B x x_one_le actual_B_decay)
open scoped BigOperators ENNReal InnerProductSpace
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 500000

noncomputable def W (n : ℕ) (q : Occ) : ℝ := (x n)^(-1/3:ℝ)*(1+energy q)
lemma x_pos (n : ℕ) : 0<x n := zero_lt_one.trans_le (x_one_le n)
lemma W_nonneg (n : ℕ) (q : Occ) : 0≤ W n q :=
  mul_nonneg (Real.rpow_nonneg (x_pos n).le _) (by linarith [energy_nonneg q])

noncomputable def rowEnergy (u : RowFock) (n : ℕ) : ℝ :=
  ∑' q : Occ, W n q ^2*‖u n q‖^2

/-- True weighted H₀ graph, keeping all volume sites and all occupation
states. This is the earlier original K graph's weighted energy output. -/
def commonGraph (u : RowFock) : Prop :=
  (∀ n, Summable (fun q : Occ => W n q^2*‖u n q‖^2)) ∧ Summable (rowEnergy u)

lemma x_decay_le_one (n : ℕ) : (x n)^(-1/3:ℝ)≤1 := by
  simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : 0<(1:ℝ))
    (x_one_le n) (by norm_num : (-1/3:ℝ)≤0)

/-- Exact original pointwise G coefficient bound, including the extra
x^-1/3 factor and unbounded true Fock energy. -/
theorem actual_G_weight (κ ε : ℝ) (hκ : 0≤κ) (hε : 0<ε) (hε' : ε≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ n q,
      0≤B κ ε n*(1+energy q) ∧
      B κ ε n*(1+energy q)≤C*(x n)^(-1/3:ℝ)*W n q := by
  obtain ⟨C,hC,hB⟩ := actual_B_decay κ ε hκ hε hε'
  refine ⟨C,hC,fun n q => ⟨mul_nonneg (hB n).1 (by linarith [energy_nonneg q]),?_⟩⟩
  calc
    _ ≤ (C*(x n)^(-2/3:ℝ))*(1+energy q) :=
      mul_le_mul_of_nonneg_right (hB n).2 (by linarith [energy_nonneg q])
    _ = _ := by
      unfold W
      rw [show (-2/3:ℝ)=(-1/3:ℝ)+(-1/3:ℝ) by ring,Real.rpow_add (x_pos n)]
      ring

/-- Exact original free square-root energy row is well-defined at each
actual site on the genuine weighted graph. -/
lemma raw_summable (u : RowFock) (hu : commonGraph u) (n : ℕ) :
    Summable (fun q : Occ => (1+energy q)*‖u n q‖^2) := by
  let d := (x n)^(-1/3:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos (x_pos n) _
  have hs := ((fock_square_summable (u n)).add (hu.1 n)).mul_left d⁻¹
  apply hs.of_nonneg_of_le (fun q => mul_nonneg (by linarith [energy_nonneg q]) (sq_nonneg _))
  intro q
  have hW : W n q≤1+W n q^2 := by nlinarith [sq_nonneg (W n q-1/2)]
  have he : 1+energy q=d⁻¹*W n q := by
    unfold W d
    rw [← mul_assoc, inv_mul_cancel₀ hd.ne',one_mul]
  rw [he]
  calc
    _ ≤ (d⁻¹*(1+W n q^2))*‖u n q‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hd.le)) (sq_nonneg _)
    _ = _ := by ring

noncomputable def rawSqrt (u : RowFock) (hu : commonGraph u) (n : ℕ) : Fock :=
  ⟨fun q => Real.sqrt (1+energy q) • u n q,memℓp_gen (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply (raw_summable u hu n).congr
    intro q
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (by linarith [energy_nonneg q] : 0≤1+energy q)])⟩

/-- The true H₀ half power and inverse-half normalization cancel
pointwise in every actual occupation. -/
theorem actual_normalized_raw (u : RowFock) (hu : commonGraph u) (n : ℕ) (q : Occ) :
    normalized (rawSqrt u hu n) q=u n q := by
  have hp : 0<Real.sqrt (1+energy q) := Real.sqrt_pos.2 (by linarith [energy_nonneg q])
  change (1/Real.sqrt (1+energy q)) • (Real.sqrt (1+energy q) • u n q)=_
  rw [smul_smul,one_div,inv_mul_cancel₀ hp.ne',one_smul]

noncomputable def GRow (κ ε : ℝ) (u : RowFock) (hu : commonGraph u) (n : ℕ) : Fock :=
  (Real.sqrt (B κ ε n):ℂ) • rawSqrt u hu n

lemma GRow_sq (κ ε : ℝ) (hκ : 0≤κ) (u : RowFock) (hu : commonGraph u) (n : ℕ) :
    ‖GRow κ ε u hu n‖^2=
      ∑' q : Occ,B κ ε n*(1+energy q)*‖u n q‖^2 := by
  have hB : 0≤B κ ε n := by unfold B; positivity
  rw [← fock_norm_sq]
  apply tsum_congr
  intro q
  change ‖(Real.sqrt (B κ ε n):ℂ) • (Real.sqrt (1+energy q):ℝ) • u n q‖^2=_
  simp [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt hB,Real.sq_sqrt (by linarith [energy_nonneg q] : 0≤1+energy q)]
  ring

/-- From the actual regularized inverse-volume calculation, the entire
true G row family is square-summable, controlled by the genuine
unbounded weighted H₀ graph. -/
theorem actual_G_graph (κ ε : ℝ) (hκ : 0≤κ) (hε : 0<ε) (hε' : ε≤2)
    (u : RowFock) (hu : commonGraph u) :
    ∃ C : ℝ,0≤C ∧
    Summable (fun n => ‖GRow κ ε u hu n‖^2) ∧
    (∑' n, ‖GRow κ ε u hu n‖^2)≤C*(‖u‖^2+∑' n,rowEnergy u n) := by
  obtain ⟨C,hC,hW⟩ := actual_G_weight κ ε hκ hε hε'
  have hrow : ∀ n, ‖GRow κ ε u hu n‖^2≤ C*(‖u n‖^2+rowEnergy u n) := by
    intro n
    rw [GRow_sq κ ε hκ u hu n,← fock_norm_sq]
    have hj : ∀ q : Occ,B κ ε n*(1+energy q)*‖u n q‖^2 ≤
        C*(‖u n q‖^2+W n q^2*‖u n q‖^2) := by
      intro q
      have hw := (hW n q).2
      have hw2 : C*(x n)^(-1/3:ℝ)*W n q ≤ C*W n q := by
        have hdec : C*(x n)^(-1/3:ℝ)≤C := by
          simpa using (mul_le_mul_of_nonneg_left (x_decay_le_one n) hC)
        exact mul_le_mul_of_nonneg_right hdec (W_nonneg n q)
      have hw3 : W n q≤1+W n q^2 := by nlinarith [sq_nonneg (W n q-1/2)]
      calc
        _ ≤ (C*(1+W n q^2))*‖u n q‖^2 :=
          mul_le_mul_of_nonneg_right (hw.trans (hw2.trans (mul_le_mul_of_nonneg_left hw3 hC))) (sq_nonneg _)
        _ = _ := by ring
    have hdom := ((fock_square_summable (u n)).add (hu.1 n)).mul_left C
    have hs := hdom.of_nonneg_of_le (fun q => mul_nonneg (hW n q).1 (sq_nonneg _)) hj
    calc
      _ ≤ ∑' q : Occ,C*(‖u n q‖^2+W n q^2*‖u n q‖^2) := hs.tsum_le_tsum hj hdom
      _ = _ := by
        rw [tsum_mul_left,Summable.tsum_add (fock_square_summable (u n)) (hu.1 n)]
        rfl
  have hs : Summable (fun n => ‖u n‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp u).summable (by norm_num)
  have hdom := (hs.add hu.2).mul_left C
  have hsum := hdom.of_nonneg_of_le (fun n => sq_nonneg _) hrow
  refine ⟨C,hC,hsum,(hsum.tsum_le_tsum hrow hdom).trans ?_⟩
  rw [tsum_mul_left,Summable.tsum_add hs hu.2]
  have he : (∑' n,‖u n‖^2)=‖u‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) u).symm
  rw [he]

noncomputable def G (κ ε : ℝ) (hκ : 0≤κ) (hε : 0<ε) (hε' : ε≤2)
    (u : RowFock) (hu : commonGraph u) : RowFock :=
  ⟨fun n => GRow κ ε u hu n,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (actual_G_graph κ ε hκ hε hε' u hu).choose_spec.2.1)⟩

/-- Actual S=1⊗S_F on all original volume rows, not on a volume cutoff. -/
noncomputable def siteS (u : RowFock) : RowFock :=
  ⟨fun n => interactionFactor (u n),memℓp_gen (by
    have hs : Summable (fun n => ‖u n‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp u).summable (by norm_num)
    have ht := hs.mul_left (‖interactionFactor‖^2)
    have hb : ∀ n, ‖interactionFactor (u n)‖^2≤‖interactionFactor‖^2*‖u n‖^2 := by
      intro n
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (interactionFactor.le_opNorm (u n)) 2
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using ht.of_nonneg_of_le (fun n=>sq_nonneg _) hb)⟩

lemma siteS_selfadjoint_pairing (u v : RowFock) :
    ⟪u,siteS v⟫_ℂ=⟪siteS u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change ⟪u n,interactionFactor (v n)⟫_ℂ=⟪interactionFactor (u n),v n⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,interactionFactor_selfadjoint]

/-- Actual complete volume/Fock form equality. The factor on each site
is the already constructed original S_F, paired on the genuine
unnormalized H₀ half-energy inputs; its original occupation normalization
cancels exactly by actual_normalized_raw. -/
theorem actual_volume_fock_factorization (κ ε : ℝ) (hκ : 0≤κ) (hε : 0<ε) (hε' : ε≤2)
    (u v : RowFock) (hu : commonGraph u) (hv : commonGraph v) :
    ⟪G κ ε hκ hε hε' u hu,siteS (G κ ε hκ hε hε' v hv)⟫_ℂ =
      ∑' n : ℕ,(B κ ε n) • ⟪rawSqrt u hu n,interactionFactor (rawSqrt v hv n)⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change ⟪GRow κ ε u hu n,interactionFactor (GRow κ ε v hv n)⟫_ℂ=_
  rw [GRow,GRow,map_smul,inner_real_weights,
    ← pow_two,Real.sq_sqrt (by unfold B; positivity : 0≤B κ ε n)]

#print axioms actual_G_weight
#print axioms actual_normalized_raw
#print axioms actual_G_graph
#print axioms siteS_selfadjoint_pairing
#print axioms actual_volume_fock_factorization
end LQG.Phenomenology.GowdyOriginalVolumeFockFormRepair
