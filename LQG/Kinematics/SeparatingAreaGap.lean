import LQG.Kinematics.CutColourParity
import LQG.Kinematics.GaugeReducedArea
import LQG.Kinematics.AreaSpectralGap
/-! The positive Gauss area for a separating cut of a finite graph has a
larger universal lower bound than the unconstrained open-surface
one-puncture gap. Applies to distinct transverse nonvertex punctures,
with no boundary charges. The estimate is an operator resolvent statement. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Cut
open Finset Block Area LQG.Kinematics.Diagonal
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem magnitude_subadd (a b:ℕ) :
    Real.sqrt (rad (a+b)) ≤ Real.sqrt (rad a)+Real.sqrt (rad b) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have prod := mul_le_mul (spin_le_magnitude a) (spin_le_magnitude b)
    (by positivity : 0≤(b:ℝ)/2) (Real.sqrt_nonneg _)
  have hrA := Real.sq_sqrt (rad_nn a)
  have hrB := Real.sq_sqrt (rad_nn b)
  unfold rad at *; push_cast; nlinarith

theorem area_sum_bound (p:Finset E) (n:E→ℕ) :
    Real.sqrt (rad (∑ e ∈ p,n e))≤∑ e ∈ p,Real.sqrt (rad (n e)) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp [rad]
  | insert e p ne ih =>
    rw [sum_insert ne,sum_insert ne]
    exact (magnitude_subadd _ _).trans (add_le_add le_rfl ih)

theorem separating_weights (Γ:Graph V E) (b:V→Bool) (i:Index Γ) :
    (∑ e ∈ partition Γ b, Real.sqrt (rad (i.1 e)))=0 ∨
      Real.sqrt 2 ≤ ∑ e ∈ partition Γ b, Real.sqrt (rad (i.1 e)) := by
  have even := physical_even Γ b i
  by_cases h : degree Γ b i.1=0
  · apply Or.inl; apply sum_eq_zero; intro e he
    have le : i.1 e≤degree Γ b i.1 := single_le_sum (fun _ _=>Nat.zero_le _) he
    have hz : i.1 e=0 := by omega
    simp [hz,rad]
  · apply Or.inr
    obtain ⟨k,hk⟩ := even
    have lower : 2≤degree Γ b i.1 := by omega
    have lowerR : (2:ℝ)≤(degree Γ b i.1:ℝ) := by exact_mod_cast lower
    have radBound : (2:ℝ)≤rad (degree Γ b i.1) := by
      unfold rad; nlinarith [mul_nonneg (sub_nonneg.mpr lowerR) (by positivity : (0:ℝ)≤(degree Γ b i.1:ℝ)+4)]
    exact (Real.sqrt_le_sqrt radBound).trans (area_sum_bound _ _)

theorem separating_resolvent (Γ:Graph V E) (b:V→Bool) (k t:ℝ)
    (hk:0<k) (ht:0<t) (lt:t<k*Real.sqrt 2) (v:Γ.gaussSpace) :
    ∃ x : (gaussArea Γ (partition Γ b) k).domain,
      gaussArea Γ (partition Γ b) k x - (t:ℂ) • x.val = v ∧
      ‖x.val‖ ≤ (min t (k*Real.sqrt 2-t))⁻¹*‖v‖ ∧
      ∀ u : (gaussArea Γ (partition Γ b) k).domain,
        gaussArea Γ (partition Γ b) k u - (t:ℂ) • u.val = v → u=x := by
  apply solve_shift (gaussBasis Γ) (fun i=>areaValue (partition Γ b) k i.1) (t:ℂ) _ (lt_min ht (sub_pos.mpr lt)) _ v
  intro i
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold areaValue
  obtain zero|large := separating_weights Γ b i
  · simpa [zero,abs_of_pos ht] using min_le_left t (k*Real.sqrt 2-t)
  · have hb:=mul_le_mul_of_nonneg_left large hk.le
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

#print axioms separating_weights
#print axioms separating_resolvent
end LQG.Kinematics.Graph.Spin.Cut
