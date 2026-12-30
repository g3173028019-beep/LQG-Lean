import LQG.Kinematics.WilsonGraphFrame
/-! A genuine finite root-colour insertion at the puncture of
a curved Wilson edge. Pulling to the mark replaces the external
rotation by the conjugate around the small curve/chord loop.
Following the actual subedge gives the exact Gauss generator,
including before differentiating. -/
namespace LQG.Kinematics.RadialFlux
open Lean.Grind
open LQG.Kinematics.PetalOrientation LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {R:Type}[CommRing R]
def loopAt (u chord:Spin R):Spin R:=u*chord⁻¹
def conjugate (g h:Spin R):Spin R:=g*h*g⁻¹
def insertion (u p x tail:Spin R):Spin R:=u*(p⁻¹*x*p)*tail
theorem relative_transport (u p x tail:Spin R):
 insertion u p x tail=conjugate (loopAt u p) x*(u*tail):=by
 simp only [insertion,conjugate,loopAt,assoc,inv_mul,inv_inv,inv_left]
theorem graph_aligned (u x tail:Spin R):insertion u u x tail=x*(u*tail):=by
 simp only [insertion,assoc,inv_right]
theorem one_gauge_insertion (u v t w x:Spin R):
 insertion u u x t*(insertion v v x w)⁻¹=conjugate x ((u*t)*(v*w)⁻¹):=by
 simp only [graph_aligned,conjugate,inv_mul,assoc]
theorem invariant_closed (u v t w x:Spin R):
 (insertion u u x t*(insertion v v x w)⁻¹).val.tr=((u*t)*(v*w)⁻¹).val.tr:=by
 rw [one_gauge_insertion]
 exact Q.tr_conjugate x.val _ x.property
/-- Conjugacy-class averaging around the mark may be computed
after cyclically moving the two relative loop frames together. -/
theorem frame_word (g k h x:Spin R):
 conjugate g h*x*(conjugate k h)⁻¹=conjugate g
  (h*(g⁻¹*x*k)*h⁻¹*(k⁻¹*g)):=by
 simp only [conjugate,assoc,inv_mul,inv_inv,inv_right,inverseR,unitR]
#print axioms relative_transport
#print axioms invariant_closed
#print axioms frame_word
end LQG.Kinematics.RadialFlux
