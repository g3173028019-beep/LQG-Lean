import LQG.Kinematics.AnalyticMeshOpenFaceGrid
/-! An actual square plaquette of bounded regular parallel transport
has small Wilson defect, without a logarithm, gauge fixing, curvature
series or commutative edge approximation. The Haar continuum plate
instead approaches unit defect. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Chord
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin Q V)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def delta (p:Spin R):R:=1-p.val.s
def length2 (p:Spin R):R:=(1-p.val.s)*(1-p.val.s)+p.val.v.dot p.val.v
theorem two_delta (p:Spin R):2*delta p=length2 p:=by
 have norm:=p.property;dsimp [delta,length2,Q.norm] at norm ⊢;grind
private theorem sqnn (x:R):0≤x*x:=by
 by_cases hi:0≤x;exact OrderedRing.mul_nonneg hi hi
 have q:=OrderedRing.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
theorem nonnegative (p:Spin R):0≤delta p:=by
 have id:=two_delta p;have a:=sqnn (1-p.val.s);have b:=sqnn p.val.v.x;have c:=sqnn p.val.v.y;have d:=sqnn p.val.v.z
 dsimp only [length2,V.dot] at id;grind
theorem product (a b:Spin R):delta (a*b)≤2*(delta a+delta b):=by
 have x:=sqnn (2-a.val.s-b.val.s);have y:=sqnn (a.val.v.x-b.val.v.x)
 have z:=sqnn (a.val.v.y-b.val.v.y);have w:=sqnn (a.val.v.z-b.val.v.z)
 have an:=a.property;have bn:=b.property
 change 1-(a.val.s*b.val.s-a.val.v.dot b.val.v)≤2*((1-a.val.s)+(1-b.val.s))
 dsimp only [Q.norm,V.dot] at an bn ⊢;grind
theorem flip (p:Spin R):delta p⁻¹=delta p:=rfl
theorem square {n:Nat}(A:Edges n→Spin R)(f:Faces n)(ε:R)(each:∀e,delta (A e)≤ε):
 0≤delta ((face f).val A) ∧ delta ((face f).val A)≤16*ε:=by
 refine ⟨nonnegative _,?_⟩
 let a:=A (H f.1 f.2.castSucc);let b:=A (Vt f.1.succ f.2);let c:=A (H f.1 f.2.succ);let d:=A (Vt f.1.castSucc f.2)
 change delta ((((1*a)*b)*c⁻¹)*d⁻¹)≤_
 rw [unitL,assoc (a*b) c⁻¹ d⁻¹]
 have top:=product (a*b) (c⁻¹*d⁻¹);have bottom:=product a b;have reverse:=product c⁻¹ d⁻¹
 rw [flip,flip] at reverse
 have aa:delta a≤ε:=each _;have bb:delta b≤ε:=each _;have cc:delta c≤ε:=each _;have dd:delta d≤ε:=each _
 grind
#print axioms two_delta
#print axioms square
end LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Chord
