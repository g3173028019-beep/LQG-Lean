import LQG.Phenomenology.HorizonLargeLevelPressure
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Convergence of the fixed-k area coefficients
For every level at least two there is a unique positive entropy pressure
root. Their limit is the root of the infinite SU(2) sum with true
puncture areas and degeneracies a+1, not an analytic extrapolation of
the spin-half slope. No rate uniform in area or subleading microcanonical
double-scaling law follows from this coefficient limit alone.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real Set Filter Topology
noncomputable section

theorem classic_pos (u β : ℝ) (j : ℕ) : 0<classicalTerm u β j := by
  unfold classicalTerm boltzmann;positivity

theorem term_strict {x y u : ℝ} (hu : 0<u) (hxy : x<y) (j : ℕ) :
    classicalTerm u y j<classicalTerm u x j := by
  unfold classicalTerm boltzmann
  apply mul_lt_mul_of_pos_right _ (by positivity)
  apply exp_lt_exp.mpr
  nlinarith [mul_lt_mul_of_pos_right hxy (cArea_pos hu j)]

theorem classic_bound {u b t : ℝ} (hu : 0<u) (hb : 0<b) (hbt : b≤t) (j : ℕ) :
    ‖classicalTerm u t j‖≤geometricBound u b j := by
  rw [Real.norm_eq_abs,abs_of_pos (classic_pos _ _ _)]
  have h := boltzmann_bound hu hb j
  have hb' : boltzmann u t (j+1)≤boltzmann u b (j+1) := by
    unfold boltzmann;apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hbt (cArea_pos hu j).le]
  unfold classicalTerm geometricBound
  rw [mul_comm _ (exp _ ^ j)]
  exact mul_le_mul_of_nonneg_right (hb'.trans h) (by positivity)

theorem classic_summable {u b : ℝ} (hu : 0<u) (hb : 0<b) : Summable (classicalTerm u b) :=
  (geometric_summable hu hb).of_norm_bounded (fun j=>classic_bound hu hb le_rfl j)

theorem classic_strict {u x y : ℝ} (hu : 0<u) (hx : 0<x) (hxy : x<y) :
    classicalPressure u y<classicalPressure u x :=
  Summable.tsum_lt_tsum_of_nonneg (fun _=>(classic_pos _ _ _).le) (fun j=>(term_strict hu hxy j).le)
    (term_strict hu hxy 0) (classic_summable hu hx)

theorem classic_cont {u b : ℝ} (hu : 0<u) (hb : 0<b) :
    ContinuousAt (classicalPressure u) b := by
  have ht : ∀j, Continuous (fun t=>classicalTerm u t j) := fun j=>by
    unfold classicalTerm boltzmann;fun_prop
  have hh:=tendsto_tsum_of_dominated_convergence (geometric_summable hu (show 0<b/2 by linarith))
    (fun j=>(ht j).continuousAt (x:=b)) (by
      filter_upwards [eventually_gt_nhds (show b/2<b by linarith)] with t h
      exact fun j=>classic_bound hu (by linarith) h.le j)
  exact hh

theorem classic_cold {u : ℝ} (hu : 0<u) : Tendsto (classicalPressure u) atTop (𝓝 0) := by
  have ht (j : ℕ) : Tendsto (fun t=>classicalTerm u t j) atTop (𝓝 0) := by
    have he := tendsto_neg_atTop_atBot.atBot_mul_const (cArea_pos hu j)
    simpa [classicalTerm,boltzmann,Function.comp_def] using (tendsto_exp_atBot.comp he).mul_const ((j:ℝ)+2)
  have hh:=tendsto_tsum_of_dominated_convergence (geometric_summable hu (show (0:ℝ)<1 by norm_num)) ht
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht;exact fun j=>classic_bound hu (by norm_num) ht j)
  unfold classicalPressure
  simpa [classicalPressure] using hh

theorem classical_root_exists_unique {u : ℝ} (hu : 0<u) :
    ∃! β : ℝ, 0<β ∧ classicalPressure u β=1 := by
  let a:=colorArea u 1
  let x:=log (3/2:ℝ)/a
  have ha : 0<a:=cArea_pos hu 0
  have hx : 0<x:=div_pos (log_pos (by norm_num)) ha
  have hB : 1<classicalPressure u x := by
    have hter : classicalTerm u x 0=4/3 := by
      dsimp [classicalTerm,boltzmann,x]
      rw [show -(log (3/2:ℝ)/a)*colorArea u 1= -log (3/2:ℝ) by change -(log (3/2:ℝ)/a)*a=_;field_simp,
        exp_neg,exp_log (by norm_num)]
      norm_num
    exact lt_of_lt_of_le (show 1<classicalTerm u x 0 by rw [hter];norm_num)
      ((classic_summable hu hx).le_tsum 0 (fun j _=>(classic_pos _ _ j).le))
  obtain ⟨y,hy,hxy⟩:=(((classic_cold hu).eventually_lt_const (show (0:ℝ)<1 by norm_num)).and
    (eventually_gt_atTop x)).exists
  have hc : ContinuousOn (classicalPressure u) (Icc x y):=fun t ht=>(classic_cont hu (hx.trans_le ht.1)).continuousWithinAt
  obtain ⟨b,hb,hR⟩:=intermediate_value_Icc' hxy.le hc
    (show (1:ℝ)∈Icc (classicalPressure u y) (classicalPressure u x) from ⟨hy.le,hB.le⟩)
  have hbp := hx.trans_le hb.1
  refine ⟨b,⟨hbp,hR⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t b with h|h|h
  · have hh:=classic_strict hu ht.1 h;linarith [ht.2]
  · exact h
  · have hh:=classic_strict hu hbp h;linarith [ht.2]

/-- No selection ambiguity: the finitely many k<2 values are irrelevant,
and for every k≥2 the positive root is already unique. -/
theorem critical_coefficients_converge {u β : ℝ} (hu : 0<u) (hb : 0<β)
    (hR : classicalPressure u β=1) {B : ℕ→ℝ}
    (hB : ∀ k,2≤k→0<B k ∧ pressure k u 0 (B k)=1) : Tendsto B atTop (𝓝 β) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hxp : 0<x
    · have hg : 1<classicalPressure u x:=hR ▸ classic_strict hu hxp hx
      filter_upwards [(finite_level_pressure_limit hu hxp).eventually_const_lt hg,
        eventually_ge_atTop (2:ℕ)] with k hk h2
      have hr := (hB k h2).2
      exact (pressure_strict (by omega : 0<k) hu).lt_iff_gt.mp (hr ▸ hk)
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
      exact (le_of_not_gt hxp).trans_lt (hB k hk).1
  · intro y hy
    have hg : classicalPressure u y<1:=hR ▸ classic_strict hu hb hy
    filter_upwards [(finite_level_pressure_limit hu (hb.trans hy)).eventually_lt_const hg,
      eventually_ge_atTop (2:ℕ)] with k hk h2
    have hr := (hB k h2).2
    exact (pressure_strict (by omega : 0<k) hu).lt_iff_gt.mp (hr ▸ hk)

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.classical_root_exists_unique
#print axioms LQG.Phenomenology.Horizon.AllSpin.critical_coefficients_converge
