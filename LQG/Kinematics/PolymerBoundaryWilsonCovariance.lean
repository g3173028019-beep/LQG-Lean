import LQG.Kinematics.PolymerBoundaryWilsonPairing
/-! The full installed Wilson network is invariant under the *actual*
proper vertex motions, including changes of each edge orientation.
Each new intermediate vertex drops out under Gauss. The cage need not
use the coordinates or frames of the geometry that it monitors. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference
open Lean.Grind MixedOrbit
open LQG.Kinematics.ClosedCarrier
open Laws
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
abbrev Links (R:Type u) [CommRing R]:=Bond5→Spin R×Spin R
def product (v:Bond5→R):R:=
 v .ab*v .ac*v .bc*v .an*v .bn*v .cn*v .as_*v .bs*v .cs
def witness (h:Links R):R:=product fun e=>faceChar (h e).1 (h e).2
def oriented (h:Links R)(i:Orient):Spin R×Spin R:=
 if i.2 then ((h i.1).1⁻¹,(h i.1).2⁻¹) else h i.1
theorem edge_orientation (h:Links R)(i:Orient):
 faceChar (oriented h i).1 (oriented h i).2=faceChar (h i.1).1 (h i.1).2:=by
 obtain ⟨e,b⟩:=i;cases b <;> first | rfl | exact reverse .. 
theorem proper_witness (h:Links R):
 witness (fun e=>oriented h (rd (e,false)))=witness h ∧
 witness (fun e=>oriented h (fd (e,false)))=witness h:=by
 simp only [witness,edge_orientation]
 constructor <;> dsimp [product,fd,rd,fb,rb] <;> grind
theorem vertex_witness (h:Links R)(u:Site→Spin R):
 witness (fun e=>(u (tips e).1*(h e).1*(u (tips e).2)⁻¹,
                  u (tips e).1*(h e).2*(u (tips e).2)⁻¹))=witness h:=by
 simp only [witness,gauss]
theorem cut_gauss (u v m a b:Spin R):
 ((u*a*m⁻¹)*(m*b*v⁻¹))=u*(a*b)*v⁻¹:=by simp only [assoc,inv_left]
theorem subdivided_witness (h k:Links R)(u v m n:Bond5→Spin R):
 witness (fun e=>((u e*(h e).1*(m e)⁻¹)*(m e*(k e).1*(v e)⁻¹),
                  (u e*(h e).2*(n e)⁻¹)*(n e*(k e).2*(v e)⁻¹)))=
 witness (fun e=>((h e).1*(k e).1,(h e).2*(k e).2)):=by
 simp only [witness,cut_gauss,gauss]
#print axioms proper_witness
#print axioms vertex_witness
#print axioms subdivided_witness
end LQG.Kinematics.PetalOrientation.WilsonReference
