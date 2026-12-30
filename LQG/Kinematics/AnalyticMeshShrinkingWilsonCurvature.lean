import LQG.Kinematics.PolymerFundamentalWilsonReference
/-! Regulator behavior for a single genuine vacuum-Haar loop. Scalar
Wilson, nonnegative plaquette action, and the matrix curvature estimator
are different observables. Compute their physical SU(2) moments from
Haar invariance and unit norm, not Gaussian small-angle assumptions. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Fund.SmallLoop
open Lean.Grind Tetra MixedOrbit
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def wilson (q:Spin R):R:=q.val.s
def action (q:Spin R):R:=1-wilson q
def strength (a:R)(q:Spin R):V R:=V.scale a⁻¹ q.val.v
def energy (a:R)(q:Spin R):R:=(strength a q).dot (strength a q)
theorem scalar_formula (q:Spin R):2*wilson q=tr q:=rfl
private theorem halves:(2:R)*2⁻¹=1:=Field.mul_inv_cancel (by grind)
private theorem quarters:(4:R)*4⁻¹=1:=Field.mul_inv_cancel (by grind)
theorem first_two (M:Haar R):M.I wilson=0 ∧ 4*M.I (fun q=>wilson q*wilson q)=1:=by
 have w:wilson=(fun q:Spin R=>(2:R)⁻¹*tr q):=by funext q;have h:=scalar_formula q;have v:=halves (R:=R);grind
 have s:(fun q:Spin R=>wilson q*wilson q)=(fun q=>(4:R)⁻¹*tr2 q):=by
   funext q;have v:=quarters (R:=R);dsimp [wilson,tr2,Q.tr];grind
 constructor
 · rw [w,M.scaleTest _ Test.fundamental,mean];grind
 · rw [s,M.scale _ poly_trace,fundamental_square];exact (by have v:=quarters (R:=R);grind)
theorem moments (M:Haar R):M.I action=1 ∧ 4*M.I (fun q=>action q*action q)=5:=by
 have c:Test (fun _:Spin R=>(1:R)):=.base (.constant _)
 have w:Test (wilson (R:=R)):=by
   have e:wilson=(fun q:Spin R=>(2:R)⁻¹*tr q):=by funext q;have h:=halves (R:=R);dsimp [wilson,tr,Q.tr];grind
   rw [e];exact .scalar _ .fundamental
 have ws:Test (fun q:Spin R=>wilson q*wilson q):=by
   have e:(fun q:Spin R=>wilson q*wilson q)=(fun q=>(4:R)⁻¹*tr2 q):=by
      funext q;have e:=quarters (R:=R);dsimp [wilson,tr2,Q.tr];grind
   rw [e];exact .scalar _ (.base poly_trace)
 have sums:=first_two M
 constructor
 · have e:action=(fun q:Spin R=>1+(-1)*wilson q):=by funext q;unfold action;grind
   rw [e,M.addTest c (.scalar _ w),M.norm,M.scaleTest _ w,sums.1];grind
 · have e:(fun q:Spin R=>action q*action q)=(fun q=>(1+(-2)*wilson q)+wilson q*wilson q):=by funext q;unfold action;grind
   rw [e,M.addTest (.sum c (.scalar _ w)) ws,M.addTest c (.scalar _ w),M.scaleTest _ w,M.norm];have h:=sums.1;have hs:=sums.2;grind
theorem matrix_curvature (M:Haar R){a:R}(nz:a≠0):4*a*a*M.I (energy a)=3:=by
 have inv:=Field.mul_inv_cancel nz
 have form:energy a=(fun q:Spin R=>(a⁻¹*a⁻¹)*(1+(-(4:R)⁻¹)*tr2 q)):=by
   funext q;have u:=q.property;have s:=quarters (R:=R)
   dsimp [energy,strength,Q.norm,tr2,Q.tr,V.dot,V.scale] at u ⊢
   grind
 have inside:Poly (fun q:Spin R=>1+(-(4:R)⁻¹)*tr2 q):=(Poly.constant _).add ((Poly.constant _).mul poly_trace)
 rw [form,M.scale _ inside,M.plus (Poly.constant _) ((Poly.constant _).mul poly_trace),M.scale _ poly_trace,M.norm,fundamental_square]
 have s:=quarters (R:=R);grind
#print axioms first_two
#print axioms moments
#print axioms matrix_curvature
end LQG.Kinematics.PetalOrientation.WilsonReference.Fund.SmallLoop
