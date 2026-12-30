import LQG.Continuum.PhysicalSpinTruncation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-! Fixed finite tower, all excitation occupations. Tannery justifies summing
the signed condensate-fibre limit, not merely taking it pointwise. -/
noncomputable section
open Filter Real
open scoped Topology BigOperators
namespace LQG.Continuum.CenterResidue

def productWeight {D:ℕ} (q:Fin D→ℝ) (n:Fin D→ℕ) := ∏ i,q i^(n i)
def totalEnergy {D:ℕ} (E:Fin D→ℕ) (n:Fin D→ℕ) := ∑ i,E i*(n i)

theorem summable_weight (D:ℕ) (q:Fin D→ℝ) (h:∀ i,0≤q i ∧ q i<1) :
    Summable (productWeight q) := by
  induction D with
  | zero =>
    letI : Unique (Fin 0→ℕ) := ⟨⟨fun _ => 0⟩,fun f => funext (fun x => Fin.elim0 x)⟩
    exact (hasSum_fintype _).summable
  | succ D ih =>
    let e := Fin.consEquiv (fun _:Fin (D+1)=>ℕ)
    apply e.summable_iff.1
    have h1 := summable_geometric_of_lt_one (h 0).1 (h 0).2
    have hh := ih (fun i => q i.succ) (fun i => h i.succ)
    have hp := h1.mul_of_nonneg hh (pow_nonneg (h 0).1)
      (fun n => Finset.prod_nonneg (fun i _ => pow_nonneg (h _).1 _))
    convert hp using 1
    funext p
    change (∏ i, q i ^ Fin.cons p.1 p.2 i) = _
    rw [Fin.prod_univ_succ];rfl

private theorem receiver {t:ℝ} (ht:1<t) (b:Bool) : |(sgn b*t^3)⁻¹|<1 := by
  have ht0 : 0<t := by linarith
  rw [abs_inv,abs_mul,show |sgn b|=1 by cases b <;> norm_num [sgn],one_mul,
    abs_of_pos (pow_pos ht0 3),inv_lt_one₀ (pow_pos ht0 _)]
  exact one_lt_pow₀ ht (by decide)

private theorem probe_two (b:Bool) {t:ℝ} (ht:1<t) (h2:t≤2) (r:Fin 3) : |probe b t r|≤2 := by
  have hp : 0<t := by linarith
  have hi := (inv_lt_one₀ hp).2 ht
  cases b <;> fin_cases r <;> norm_num [probe,abs_of_pos hp,abs_of_pos (inv_pos.mpr hp)] <;> linarith

theorem fixed_fibre_limit (b:Bool) {t:ℝ} (ht:1<t) (H:ℕ) (a:ℝ) :
    Tendsto (fun m => fibreNorm b (t^3/4) H a m) atTop
      (𝓝 (probe b t (residue H)*(a/t^H)/(1-(sgn b*t^3)⁻¹))) := by
  have hx := (tendsto_pow_atTop_nhds_zero_iff.mpr (receiver ht b)).comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat (rounded H)))
  have hc := ((tendsto_const_nhds (x:=1)).sub hx).const_mul (probe b t (residue H)*(a/t^H))
  have hh := hc.div_const (1-(sgn b*t^3)⁻¹)
  apply Tendsto.congr' _ (by simpa using hh)
  filter_upwards [eventually_ge_atTop H] with m hm
  simpa only [mul_inv_rev] using (finite_fibre_formula b ht (by omega: H≤3*m+1) a).symm

/-- The raw higher-spin excitation weight is t^E times its normalized product
weight. This holds before summing a single excitation mode. -/
theorem recouple {D:ℕ} (E:Fin D→ℕ) (q:Fin D→ℝ) {t:ℝ} (ht:0<t) (n:Fin D→ℕ) :
    productWeight (fun i => t^(E i)*q i) n / t^(totalEnergy E n) = productWeight q n := by
  unfold productWeight totalEnergy
  simp only [mul_pow, Finset.prod_mul_distrib,←pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  field_simp [ht.ne']

/-- Genuine signed infinite-occupation convergence for every fixed choice of
modes with 0≤q_k<1. Finiteness here is the number of species, *not* particle number. -/
theorem finite_modes_limit {D:ℕ} (b:Bool) {t:ℝ} (ht:1<t) (ht':t≤2)
    (E:Fin D→ℕ) (q:Fin D→ℝ) (hq:∀ i,0≤q i ∧ q i<1) :
    Tendsto (fun m:ℕ => ∑' n:Fin D→ℕ, fibreNorm b (t^3/4) (totalEnergy E n)
        (productWeight (fun i=>t^(E i)*q i) n) m) atTop
      (𝓝 (∑' n:Fin D→ℕ, probe b t (residue (totalEnergy E n))*productWeight q n/(1-(sgn b*t^3)⁻¹))) := by
  let c := (sgn b*t^3)⁻¹
  have hc : |c|<1 := receiver ht b
  have hD : 0<1-c := by linarith [le_abs_self c]
  have ht0 : 0<t := by linarith
  have hnorm := (summable_weight D q hq).mul_left (4/(1-c))
  apply tendsto_tsum_of_dominated_convergence hnorm
  · intro n;simpa only [recouple E q ht0] using
      fixed_fibre_limit b ht (totalEnergy E n) (productWeight (fun i=>t^(E i)*q i) n)
  · apply Filter.Eventually.of_forall
    intro m n
    have hp : 0≤productWeight q n := Finset.prod_nonneg (fun i _ => pow_nonneg (hq _).1 _)
    by_cases h : totalEnergy E n≤3*m+1
    · rw [Real.norm_eq_abs,finite_fibre_formula b ht h,recouple E q ht0]
      change |probe b t _*productWeight q n*(1-c^_)/(1-c)| ≤ _
      rw [abs_div,abs_of_pos hD,abs_mul,abs_mul,abs_of_nonneg hp]
      have hh (k:ℕ) : |1-c^k|≤2 := by
        have h := abs_sub (1:ℝ) (c^k)
        rw [abs_one,abs_pow] at h
        linarith [pow_le_one₀ (abs_nonneg c) hc.le (n:=k)]
      have hb := mul_le_mul_of_nonneg_right (probe_two b ht ht' (residue (totalEnergy E n))) hp
      have hf := mul_le_mul hb (hh (m-rounded (totalEnergy E n)+1)) (abs_nonneg _) (by positivity)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [hf]) hD.le
    · simp [fibreNorm,h];exact mul_nonneg (by positivity) hp
#print axioms summable_weight
#print axioms finite_modes_limit
end LQG.Continuum.CenterResidue
