import LQG.Canonical.RadialClockEuler
import LQG.Canonical.RadialClockSymbol
/-! Assemble all four genuine radial fields and their spatial derivatives
on the open scalar-clock branch. The local positive density, its eight
first partials, and the smearing coefficient are actual smooth fields. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open scoped ContDiff
@[local fun_prop] theorem smooth_field (f:Fld):ContDiff ℝ ∞ f.val:=f.sm
def point (d:Radial)(x:ℝ):Point:=⟨d.A x,d.B x,d.P x,d.K x,d.A.dx x,d.A.dx.dx x,d.B.dx x,d.K.dx x⟩
def Patch (d:Radial):Prop:=∀x,ScalarClock.regular (H (point d x)) (F (point d x))
theorem smooth_h (d:Radial):ContDiff ℝ ∞ (fun x=>H (point d x)):=by
  unfold H C point;dsimp only; fun_prop (disch:=intro x;have ha:=d.aPos x;have hb:=d.bPos x;positivity)
theorem smooth_f (d:Radial):ContDiff ℝ ∞ (fun x=>F (point d x)):=by
  unfold F D point;dsimp only; fun_prop (disch:=intro x;have hb:=d.bPos x;positivity)
structure Roots (d:Radial) where
  rad:Fld
  w:Fld
  rEq:∀x,rad x=ScalarClock.rad (H (point d x)) (F (point d x))
  wEq:∀x,w x=ScalarClock.value (H (point d x)) (F (point d x))
def roots (d:Radial)(h:Patch d):Roots d:=by
  let U:=fun x=>H (point d x);let V:=fun x=>F (point d x)
  have uh:ContDiff ℝ ∞ U:=smooth_h d
  have vh:ContDiff ℝ ∞ V:=smooth_f d
  have sh:ContDiff ℝ ∞ (fun x=>ScalarClock.rad (U x) (V x)):=
    ((uh.pow 2).sub vh).sqrt (fun x=>sub_ne_zero.mpr (h x).2.ne')
  have wh:ContDiff ℝ ∞ (fun x=>ScalarClock.value (U x) (V x)):=
    (uh.neg.add sh).sqrt (fun x=>ne_of_gt (add_pos (neg_pos.2 (h x).1) (ScalarClock.rad_pos (h x))))
  exact ⟨⟨_,sh⟩,⟨_,wh⟩,fun _=>rfl,fun _=>rfl⟩
structure Rules where
  A:Fld
  B:Fld
  R:Fld
  S:Fld
def physical (d:Radial)(h:Patch d):Rules:=by
  let x:=point d
  let G:Fld:=⟨fun y=>H (x y),smooth_h d⟩;let Y:Fld:=⟨fun y=>F (x y),smooth_f d⟩
  let q:=roots d h
  have sr (t:ℝ):q.rad t≠0:=(q.rEq t) ▸ (ScalarClock.rad_pos (h t)).ne'
  have sw (t:ℝ):q.w t≠0:=(q.wEq t) ▸ (ScalarClock.value_pos (h t)).ne'
  let A:Fld:=⟨fun t=> -q.w t/(2*q.rad t),by fun_prop (disch:=intro t;exact mul_ne_zero (by norm_num) (sr t))⟩
  let ff:Fld:=⟨fun t=> -1/(4*q.w t*q.rad t),by fun_prop (disch:=intro t;exact mul_ne_zero (mul_ne_zero (by norm_num) (sw t)) (sr t))⟩
  let B:Fld:=⟨fun t=>2*d.A t*(d.B t*d.K.dx t-d.P t*d.A.dx t)/(d.B t)^3*ff t,by fun_prop (disch:=intro t;exact pow_ne_zero _ (d.bPos t).ne')⟩
  let R:Fld:=⟨fun t=>d.B t*(q.w t-G t*A t),by fun_prop⟩
  let S:Fld:=⟨fun t=>d.A t*(q.w t-G t*A t-4*Y t*ff t),by fun_prop⟩
  exact ⟨A,B,R,S⟩
theorem rule_values (d:Radial)(h:Patch d)(t:ℝ):
    let r:=physical d h;let z:=point d t
    r.A t=alpha z ∧ r.B t=beta z ∧ r.R t=explicitA z ∧ r.S t=explicitB z:=by
  exact ⟨rfl,rfl,rfl,rfl⟩
def jet (d:Radial)(r:Rules):J:=by
  let z:=fun t=>combine (point d t) (r.A t) (r.B t) (r.R t) (r.S t)
  have hb(t:ℝ):d.B t≠0:=(d.bPos t).ne'
  have ha(t:ℝ):d.A t≠0:=(d.aPos t).ne'
  refine ⟨⟨fun t=>(z t).a,?_⟩,⟨fun t=>(z t).b,?_⟩,⟨fun t=>(z t).p,?_⟩,⟨fun t=>(z t).k,?_⟩,
    ⟨fun t=>(z t).u,?_⟩,⟨fun t=>(z t).v,?_⟩,⟨fun t=>(z t).s,?_⟩,⟨fun t=>(z t).t,?_⟩⟩ <;>
    dsimp only [z,combine,gradC,gradD,point] <;>
    fun_prop (disch:=intro t;have hp:=d.aPos t;have hq:=d.bPos t;positivity)
def clockJet (d:Radial)(h:Patch d):J:=jet d (physical d h)
#print axioms roots
#print axioms rule_values
#print axioms clockJet
end
end LQG.Canonical.Sphere.Clock
