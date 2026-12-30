import LQG.Canonical.ClockMomentumCurl
/-! A 3+1 limitation absent on the radial line: the strong local scalar
clock root exists, yet the shift covector divided by it is not even a
local scalar gradient. This is not a counterexample to AALM, which keeps
the spatial diffeomorphism constraints, not merely the scalar root. -/
namespace LQG.Canonical.ClockCurl
noncomputable section
open Filter Topology Vendor.Lightlike
set_option backward.isDefEq.respectTransparency false
theorem tangent_obstruction:D (0:V3)=0 ∧
    pd 0 (fun v=>D v 1) 0-pd 1 (fun v=>D v 0) 0=2:=by
  have e0:(fun v:V3=>D v 0)=fun _=>0:=by funext v;rw [actual_D];rfl
  have e1:(fun v:V3=>D v 1)=fun v=>2*Real.sin (v 0):=by funext v;rw [actual_D];rfl
  have pr:HasFDerivAt (fun v:V3=>v 0) (ContinuousLinearMap.proj 0) 0:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0).hasFDerivAt
  have h:=((Real.hasDerivAt_sin (0:ℝ)).comp_hasFDerivAt (0:V3) pr).const_mul 2
  simp only [Function.comp_def,Pi.zero_apply,Real.cos_zero,one_smul] at h
  constructor
  · rw [actual_D];ext i;fin_cases i <;>norm_num
  · rw [e0,e1,pd_const,sub_zero];unfold pd;rw [h.fderiv];norm_num [Pi.single_apply]
theorem no_clock {φ π:V3→ℝ}(hφ:ContDiff ℝ 2 φ)(hπ:DifferentiableAt ℝ π 0)(nz:π 0≠0):
    ¬(∀ᶠ x in 𝓝 (0:V3),∀i,D x i+π x*pd i φ x=0):=by
  intro eq;obtain ⟨z,c⟩:=tangent_obstruction
  have f:=necessary (A:=D) hφ hπ nz (fun i=>congrFun z i) eq 0 1
  linarith
def clock (v:V3):ℝ:=ScalarClock.value (C v) (F v)
theorem smooth_C:ContDiff ℝ 2 C:=by
  rw [show C=(fun x:V3=> -6+2*(Real.cos (x 0))^2) from funext actual_C];fun_prop
theorem smooth_F:ContDiff ℝ 2 F:=by
  rw [show F=(fun x:V3=>4*(Real.sin (x 0))^2) from funext actual_F];fun_prop
theorem smooth_value {u v:V3→ℝ}(a:ContDiff ℝ 2 u)(b:ContDiff ℝ 2 v)(s:∀x,ScalarClock.regular (u x) (v x)):
    ContDiff ℝ 2 (fun x=>ScalarClock.value (u x) (v x)):=by
  have r:ContDiff ℝ 2 (fun x=>ScalarClock.rad (u x) (v x)):=((a.pow 2).sub b).sqrt (fun x=>sub_ne_zero.mpr (s x).2.ne')
  have nz(x:V3): -u x+ScalarClock.rad (u x) (v x)≠0:=(add_pos (neg_pos.2 (s x).1) (ScalarClock.rad_pos (s x))).ne'
  exact (a.neg.add r).sqrt nz
theorem clock_smooth:ContDiff ℝ 2 clock:=smooth_value smooth_C smooth_F patch
theorem regular_but_no_lift:(∀x,0<clock x) ∧ ¬∃φ:V3→ℝ,ContDiff ℝ 2 φ ∧
    (∀ᶠ x in 𝓝 (0:V3),∀i,D x i+clock x*pd i φ x=0):=by
  refine ⟨fun x=>ScalarClock.value_pos (patch x),?_⟩
  rintro ⟨φ,s,eq⟩
  exact no_clock s (clock_smooth.differentiable (by norm_num) _) (ScalarClock.value_pos (patch _)).ne' eq
#print axioms tangent_obstruction
#print axioms no_clock
#print axioms regular_but_no_lift
end
end LQG.Canonical.ClockCurl
