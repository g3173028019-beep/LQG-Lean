import LQG.Continuum.ReggeKasnerVariationalFlow
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Attach the true physical elementary functions to the Lorentz Gram
and variational identities. The domain b²+c²<1 excludes degenerate
timelike faces. Only real derivatives inside that open causal domain
are taken. No global complex branch convention is needed.
Source-stage after the computing reset: pinned Mathlib not available
to the core-only runner. -/
noncomputable section
namespace LQG.Continuum.KasnerPhysical
open Real Set KasnerPrism
def rad (b c:ℝ):ℝ:=√(1-b^2-c^2)
def arc (b c:ℝ):ℝ:=arctan (b*c/rad b c)
def rap (x:ℝ):ℝ:=(log (1+x)-log (1-x))/2
def pair (b c:ℝ):ℝ:=rad b c*arc b c-b*rap c-c*rap b
def momentum (b c:ℝ):ℝ:= -b*arc b c/rad b c-rap c
def lapse (b c:ℝ):ℝ:=arc b c/rad b c
theorem rad_pos {b c:ℝ}(D:b^2+c^2<1):0<rad b c:=by
 exact sqrt_pos.mpr (by linarith)
theorem rad_sq {b c:ℝ}(D:b^2+c^2<1):(rad b c)^2=1-b^2-c^2:=by
 exact sq_sqrt (by linarith)
theorem rap_eq_physical_boost {x:ℝ}(X:|x|<1):rap x=artanh x:=by
 have B:=abs_lt.mp X
 rw [artanh_eq_half_log (show x∈Icc (-1) 1 from ⟨B.1.le,B.2.le⟩),
  log_div (by linarith : 1+x≠0) (by linarith : 1-x≠0)]
 unfold rap;ring
/-- The angle sits on the sign-correct arctan branch, not an arbitrary
root of a squared Gram polynomial. -/
theorem sin_quarter (b c:ℝ)(D:b^2+c^2<1):
 sin (arc b c)=b*c/√((1-b^2)*(1-c^2)):=by
 have r:=rad_pos D
 have rr:=rad_sq D
 have bd:0<1-b^2:=by nlinarith [sq_nonneg c]
 have cd:0<1-c^2:=by nlinarith [sq_nonneg b]
 have top:0<√((1-b^2)*(1-c^2)):=sqrt_pos.mpr (mul_pos bd cd)
 have g:√(1+(b*c/rad b c)^2)=√((1-b^2)*(1-c^2))/rad b c:=by
   apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg top.le r.le)).mp
   rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (mul_nonneg bd.le cd.le)]
   field_simp [r.ne'];nlinarith only [rr]
 rw [arc,Real.sin_arctan,g]
 field_simp [r.ne',top.ne']
theorem dr {b c:ℝ}(D:b^2+c^2<1):
 HasDerivAt (fun x=>rad x c) (-b/rad b c) b:=by
 have e:=(((hasDerivAt_const b (1:ℝ)).sub ((hasDerivAt_id b).pow 2)).sub_const (c^2)).sqrt
 have H:=e (by linarith : 1-b^2-c^2 ≠ 0)
 convert H using 1 <;> simp [rad] <;> ring
theorem drap {b:ℝ}(B:b^2<1):HasDerivAt rap (1/(1-b^2)) b:=by
 have p:0<1+b:=by nlinarith [sq_nonneg (b+1)]
 have m:0<1-b:=by nlinarith [sq_nonneg (b-1)]
 have d:=((((hasDerivAt_const b (1:ℝ)).add (hasDerivAt_id b)).log p.ne').sub
   (((hasDerivAt_const b (1:ℝ)).sub (hasDerivAt_id b)).log m.ne')).div_const 2
 convert d using 1 <;> simp [rap] <;> field_simp [p.ne',m.ne',show 1-b^2≠0 by linarith] <;> ring
theorem darc {b c:ℝ}(D:b^2+c^2<1):
 HasDerivAt (fun x=>arc x c) (c/((1-b^2)*rad b c)) b:=by
 have r:=rad_pos D
 have rr:=rad_sq D
 have B:0<1-b^2:=by nlinarith [sq_nonneg c]
 have C:0<1-c^2:=by nlinarith [sq_nonneg b]
 have e:= (Real.hasDerivAt_arctan (b*c/rad b c)).comp b
    (((hasDerivAt_id b).mul_const c).div (dr D) r.ne')
 convert e using 1
 · rfl
 · field_simp [B.ne',r.ne',show 1+(b*c/rad b c)^2≠0 by positivity]
   nlinarith only [rr,congrArg (fun x:ℝ=>c*b^2*x) rr,
     congrArg (fun x:ℝ=>c*x) rr,congrArg (fun x:ℝ=>c*x^2) rr]
theorem dPair {b c:ℝ}(D:b^2+c^2<1):
 HasDerivAt (fun x=>pair x c) (momentum b c) b:=by
 have B:b^2<1:=by nlinarith [sq_nonneg c]
 have r:=rad_pos D
 have h:=((((dr D).mul (darc D)).sub ((hasDerivAt_id b).mul_const (rap c))).sub ((drap B).const_mul c))
 convert h using 1
 · rfl
 · simp only [momentum];field_simp [r.ne',show 1-b^2≠0 by linarith];ring
theorem pair_symm (b c:ℝ):pair b c=pair c b:=by
 unfold pair rad arc; rw [show 1-c^2-b^2=1-b^2-c^2 by ring,show c*b=b*c by ring];ring
theorem true_lapse {b c:ℝ}(D:b^2+c^2<1):
 pair b c-b*momentum b c-c*momentum c b=lapse b c:=by
 have r:=rad_pos D
 have R:rad c b=rad b c:=by unfold rad;ring_nf
 have A:arc c b=arc b c:=by unfold arc;rw [R,mul_comm]
 simp only [pair,momentum,lapse,R,A]
 field_simp [r.ne'];nlinarith only [congrArg (fun x:ℝ=>arc b c*x) (rad_sq D)]

def cyclic (q u r a b:V3 ℝ)(h:ℝ):Slab ℝ:=
 ⟨q,u,r,a,b,h⟩
def tensorPair (f:ℝ→ℝ→ℝ)(v:V3 ℝ):V3 ℝ:=
 ⟨f v.y v.z,f v.x v.z,f v.x v.y⟩
def boosts (v:V3 ℝ):V3 ℝ:=⟨rap v.x,rap v.y,rap v.z⟩
def physicalSlab (q v:V3 ℝ)(h:ℝ):Slab ℝ:=
 cyclic q v (tensorPair rad v) (tensorPair arc v) (boosts v) h
theorem attached_action (q v:V3 ℝ)(h:ℝ):
 reduced (physicalSlab q v h)=4*h*dot3 q (tensorPair pair v):=by
 simp only [reduced,physicalSlab,cyclic,bulkKinetic,tensorPair,boosts,dot3,pair]
 ring
#print axioms sin_quarter
#print axioms dPair
#print axioms true_lapse
#print axioms attached_action
end LQG.Continuum.KasnerPhysical
