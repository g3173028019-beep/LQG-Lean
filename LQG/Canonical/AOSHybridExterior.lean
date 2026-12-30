import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
open Real
def chi (e x:ℝ):=exp ((1+e)*x)
def w (e x:ℝ):= ((2+e)^2*exp ((1+e)*x)+e^2*exp (-(1+e)*x)-((2+e)^2+e^2))/(4*(1+e)^2)
def w1 (e x:ℝ):= ((2+e)^2*exp ((1+e)*x)-e^2*exp (-(1+e)*x))/(4*(1+e))
def w2 (e x:ℝ):= ((2+e)^2*exp ((1+e)*x)+e^2*exp (-(1+e)*x))/4
def u (q x:ℝ):=exp (2*x)+q*exp (-2*x)
def u1 (q x:ℝ):=2*exp (2*x)-2*q*exp (-2*x)
def pbSq (e z:ℝ):=(z-1)*((2+e)^2*z-e^2)*((2+e)*z+e)^2/(16*(1+e)^4*z^2)
theorem w_chart (e x:ℝ) (ne:1+e≠0): w e x=(chi e x-1)*((2+e)^2*chi e x-e^2)/(4*(1+e)^2*chi e x) := by
  unfold w chi;rw [neg_mul,Real.exp_neg];field_simp [ne,(Real.exp_pos _).ne'] <;> ring
theorem physical_root (e x:ℝ) (ne:1+e≠0): pbSq e (chi e x)=w e x*(w e x+1) := by
  rw [w_chart e x ne];unfold pbSq;have z : chi e x≠0 := (Real.exp_pos _).ne';field_simp [ne,z] <;> ring
theorem w_pos {e x:ℝ} (he:0≤e) (hx:0<x): 0<w e x := by
  have a:0<1+e := by linarith
  have z:1<chi e x := Real.one_lt_exp_iff.mpr (mul_pos a hx)
  have S:(2+e)^2<(2+e)^2*chi e x := by simpa using mul_lt_mul_of_pos_left z (show 0<(2+e)^2 by positivity)
  rw [w_chart e x a.ne'];exact div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
theorem u_pos {q:ℝ}(hq:0≤q)(x:ℝ):0<u q x := by unfold u;positivity
theorem expSlope (a x:ℝ):HasDerivAt (fun y=>exp (a*y)) (a*exp (a*x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp
theorem w_slope (e x:ℝ)(ne:1+e≠0):HasDerivAt (w e) (w1 e x) x := by
  have hp := (expSlope (1+e) x).const_mul ((2+e)^2)
  have hm := (expSlope (-(1+e)) x).const_mul (e^2)
  have h := ((hp.add hm).sub_const ((2+e)^2+e^2)).div_const (4*(1+e)^2)
  convert h using 1 <;> (try rfl) <;> (try (funext y; simp [w,Pi.add_apply,Pi.sub_apply,Pi.div_apply]; ring)) <;> (try dsimp [w,w1]) <;> field_simp [ne] <;> ring
theorem w1_slope (e x:ℝ)(ne:1+e≠0):HasDerivAt (w1 e) (w2 e x) x := by
  have hp := (expSlope (1+e) x).const_mul ((2+e)^2)
  have hm := (expSlope (-(1+e)) x).const_mul (e^2)
  have h := (hp.sub hm).div_const (4*(1+e))
  convert h using 1 <;> (try rfl) <;> (try (funext y; simp [w1,Pi.add_apply,Pi.sub_apply,Pi.div_apply]; ring)) <;> (try dsimp [w1,w2]) <;> field_simp [ne] <;> ring
theorem u_slope (q x:ℝ):HasDerivAt (u q) (u1 q x) x := by
  convert (expSlope 2 x).add ((expSlope (-2) x).const_mul q) using 1 <;> (try rfl) <;> (try (funext y; simp [u,Pi.add_apply,Pi.sub_apply,mul_comm]; ring)) <;> (try dsimp [u,u1]) <;> ring
theorem horizon (e q:ℝ)(ne:1+e≠0):w e 0=0 ∧ w1 e 0=1 ∧ w2 e 0=1+e+e^2/2 ∧ u q 0=1+q ∧ u1 q 0=2*(1-q) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [w,w1,w2,u,u1] <;> field_simp [ne] <;> ring
#print axioms physical_root
#print axioms w_slope
#print axioms horizon
end
end LQG.Canonical.AOS.Hybrid
