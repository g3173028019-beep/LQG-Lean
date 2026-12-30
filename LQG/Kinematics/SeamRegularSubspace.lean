import LQG.Kinematics.SeamMagneticOrbit
import Mathlib.Topology.Algebra.Module.Cardinality
/-! Exact maximal strongly continuous part for this *local* ambient
C¹ flow, on both unconstrained AL and Gauss Hilbert space. Unlike a
global translation its complement need not be the vacuum line. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def Quiet (u:Hilbert):Prop:=∀ n p,Active n→inner ℂ (Pin.bare n p) u=0
theorem inverse_inner (a:ℝ) (v u:Hilbert):inner ℂ v (U a u)=inner ℂ (U (-a) v) u:=by
  have eq:=(U (-a)).inner_map_map v (U a u);rw [U_add,neg_add_cancel,U_zero] at eq;exact eq.symm
theorem regular_quiet (u:Hilbert) (h:ContinuousAt (fun t=>U t u) 0):Quiet u:=by
  intro n p active
  let v:=Pin.bare n p
  let F:=fun t:ℝ=>inner ℂ v (U t u)
  have orth:Orthonormal ℂ (fun t:ℝ=>U (-t) v):=(mobile_orth n p active).comp (fun t:ℝ=> -t) neg_injective
  have count:Set.Countable (Function.support (fun t:ℝ=>‖inner ℂ (U (-t) v) u‖^2)):=(orth.inner_products_summable u).countable_support
  have hc:ContinuousAt F 0:=continuousAt_const.inner h
  have every:F 0∈closure ({0}:Set ℂ):=by
    apply hc.continuousWithinAt.mem_closure (count.dense_compl ℝ 0)
    intro t ht
    have z:‖inner ℂ (U (-t) v) u‖^2=0:=not_ne_iff.mp ht
    change inner ℂ v (U t u)=0
    rw [inverse_inner];exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  rw [closure_singleton] at every;change inner ℂ v (U 0 u)=0 at every;rwa [U_zero] at every
theorem quiet_fixed (u:Hilbert) (h:Quiet u) (a:ℝ):U a u=u:=by
  apply sub_eq_zero.mp;apply Pin.detects;intro n p
  rw [inner_sub_right,inverse_inner];apply sub_eq_zero.mpr
  by_cases m:Active n
  · rw [h n p m,actual_state];apply h;rw [color_shift];exact active_slide _ m
  · rw [static_support n m]
theorem regular_iff_fixed (u:Hilbert):ContinuousAt (fun t=>U t u) 0 ↔ ∀t,U t u=u:=by
  constructor
  · intro h;exact quiet_fixed u (regular_quiet u h)
  · intro h;rw [show (fun t:ℝ=>U t u)=(fun _:ℝ=>u) from funext h];exact continuousAt_const
theorem regular_iff_no_moving_spin (u:Hilbert):ContinuousAt (fun t=>U t u) 0 ↔ Quiet u:=by
  exact ⟨regular_quiet u,fun h=>(regular_iff_fixed u).mpr (quiet_fixed u h)⟩
theorem gauss_regular_iff (u:SpinChart.fixed):ContinuousAt (fun t=>gauss t u) 0 ↔ Quiet u.val:=by
  constructor
  · intro h;apply regular_quiet u.val;exact continuous_subtype_val.continuousAt.comp h
  · intro h
    have f (t:ℝ):gauss t u=u:=Subtype.ext (quiet_fixed u.val h t)
    rw [show (fun t:ℝ=>gauss t u)=(fun _:ℝ=>u) from funext f];exact continuousAt_const
#print axioms regular_iff_no_moving_spin
#print axioms gauss_regular_iff
end LQG.Kinematics.Graph.Curved.Atlas.Seam
