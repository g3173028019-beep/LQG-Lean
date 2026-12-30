import LQG.Kinematics.TripletWilsonTraceLaw
/-! A normalized, nonconstant, spin-one loop made out of two actual
parallel transports (oppositely directed when traversing the loop).
An unknown subsegment of either limb, not merely the whole new edge,
makes the loop orthogonal to every test independent of that subsegment.
The argument needs only the polynomial identities of compact SU(2) Haar
and tolerates arbitrary fixed, noncommuting surrounding transports. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference
open Lean.Grind Tetra MixedOrbit
open LQG.Kinematics.Trefoil.Fiber (Mean)
open LQG.Kinematics.ClosedCarrier
open Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def faceChar (a b:Spin R):R:=vectorChar (b⁻¹*a)
theorem cyclic (a b:Spin R):vectorChar (a*b)=vectorChar (b*a):=by
 rw [is_triplet,is_triplet];unfold tr2
 change (a.val.prod b.val).tr * (a.val.prod b.val).tr-1=_
 rw [Q.tr_cyclic a.val b.val];rfl
theorem inverse (a:Spin R):vectorChar a⁻¹=vectorChar a:=by
 rw [is_triplet,is_triplet];rfl
theorem conjugate (k a:Spin R):vectorChar (k*a*k⁻¹)=vectorChar a:=by
 rw [cyclic (k*a),inv_left]
theorem exchange (a b:Spin R):faceChar a b=faceChar b a:=by
 unfold faceChar; rw [←inverse (b⁻¹*a),inv_mul,inv_inv]
theorem reverse (a b:Spin R):faceChar a⁻¹ b⁻¹=faceChar a b:=by
 rw [exchange a b];unfold faceChar;rw [inv_inv,cyclic]
theorem gauss (l r a b:Spin R):faceChar (l*a*r⁻¹) (l*b*r⁻¹)=faceChar a b:=by
 unfold faceChar
 have regroup:(l*b*r⁻¹)⁻¹*(l*a*r⁻¹)=r*(b⁻¹*a)*r⁻¹:=by
   simp only [inv_mul,inv_inv,assoc,inv_left]
 rw [regroup,conjugate]
theorem chi_poly :Poly (vectorChar (R:=R)):=by
 have e:(vectorChar (R:=R))=(fun x=>tr2 x-1):=funext is_triplet
 rw [e];exact poly_trace.sub (Poly.constant 1)
theorem haar_zero (M:Mean R):M.I vectorChar=0:=by
 have e:(vectorChar (R:=R))=(fun x=>tr2 x+(-1:R)):=by
  funext x;rw [is_triplet];grind
 rw [e,M.plus poly_trace (Poly.constant _),fundamental_square,M.norm];grind
theorem cut (a b k x:Spin R):faceChar (a*x*b) k=vectorChar ((b*k⁻¹*a)*x):=by
 unfold faceChar;rw [←assoc k⁻¹,cyclic (k⁻¹*(a*x))]
 simp only [assoc]
theorem private_mean (M:Mean R)(a b k:Spin R)(c:R):
 M.I (fun x=>c*faceChar (a*x*b) k)=0:=by
 simp only [cut];rw [M.scale _ (Poly.left _ chi_poly),M.shift chi_poly,haar_zero];grind
theorem private_norm (M:Mean R)(a b k:Spin R)(c:R):
 M.I (fun x=>c*(faceChar (a*x*b) k*faceChar (a*x*b) k))=c:=by
 simp only [cut];rw [M.scale _ (Poly.left _ (chi_poly.mul chi_poly)),
  M.shift (chi_poly.mul chi_poly),unit_triplet];grind
theorem private_return (M:Mean R)(a b k:Spin R)(c:R):
 M.I (fun x=>c*faceChar k (a*x*b))=0 ∧
 M.I (fun x=>c*(faceChar k (a*x*b)*faceChar k (a*x*b)))=c:=by
 simp only [exchange k (a*_ * b)]
 exact ⟨private_mean _ _ _ _ _,private_norm _ _ _ _ _⟩
#print axioms gauss
#print axioms private_mean
#print axioms private_return
end LQG.Kinematics.PetalOrientation.WilsonReference
