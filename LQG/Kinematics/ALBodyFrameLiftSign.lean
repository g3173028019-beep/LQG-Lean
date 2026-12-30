import LQG.Kinematics.AnalyticMeshGaussCentralCircle
/-! Endpoint/deck obstruction for a complete holonomy-built body
frame: G^E sees -1 act trivially, while each unit-quaternion lift
of the SO(3) frame changes to its antipode. The deck dichotomy is
derived on actual noncommuting magnetic directions. -/
namespace LQG.Kinematics.DressingDeck
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
open Spin.Central
variable {R:Type} [Field R]
def adj (k a:Spin R):Spin R:=k*a*k⁻¹
def chord (p q:Spin R):R:=(p.val.s-q.val.s)^2+
 (p.val.v.x-q.val.v.x)^2+(p.val.v.y-q.val.v.y)^2+(p.val.v.z-q.val.v.z)^2
theorem center_fixes (a:Spin R):adj minusOne a=a:=by
 apply Subtype.ext
 change ((minusOne.val.prod a.val).prod minusOne.val.bar)=a.val
 apply Q.ext <;> dsimp [minusOne,Q.prod,Q.bar,V.zero,V.scale,V.dot,V.plus,V.neg,V.cross] <;> grind
theorem left_chord (u:Spin R):chord (minusOne*u) u=4:=by
 have n:=u.property
 change u.val.s*u.val.s+u.val.v.dot u.val.v=1 at n
 change ((minusOne.val.prod u.val).s-u.val.s)^2+((minusOne.val.prod u.val).v.x-u.val.v.x)^2+ ((minusOne.val.prod u.val).v.y-u.val.v.y)^2+((minusOne.val.prod u.val).v.z-u.val.v.z)^2=4
 dsimp [chord,minusOne,Q.prod,V.zero,V.scale,V.dot,V.plus,V.cross] at *;grind
theorem right_chord (u:Spin R):chord (u*minusOne) u=4:=by
 have n:=u.property
 change u.val.s*u.val.s+u.val.v.dot u.val.v=1 at n
 change ((u.val.prod minusOne.val).s-u.val.s)^2+((u.val.prod minusOne.val).v.x-u.val.v.x)^2+ ((u.val.prod minusOne.val).v.y-u.val.v.y)^2+((u.val.prod minusOne.val).v.z-u.val.v.z)^2=4
 dsimp [chord,minusOne,Q.prod,V.zero,V.scale,V.dot,V.plus,V.cross] at *;grind
theorem id_chord (u:Spin R):chord u u=0:=by dsimp [chord];grind
def simultaneous {E:Type}(k:Spin R)(A:E→Spin R):E→Spin R:=fun e=>adj k (A e)
theorem center_trivial {E:Type}(A:E→Spin R):simultaneous minusOne A=A:=funext fun e=>center_fixes (A e)
theorem center_endpoint {E:Type}(A:E→Spin R)(f:(E→Spin R)→Spin R):
 chord (minusOne*f A) (f (simultaneous minusOne A))=4:=by rw [center_trivial,left_chord]
theorem identity_endpoint {E:Type}(A:E→Spin R)(f:(E→Spin R)→Spin R):
 chord (1*f A) (f (simultaneous 1 A))=0:=by
 have unit_inv:(1:Spin R)⁻¹=1:=by simpa only [unitR] using inverseL (1:Spin R)
 have h:simultaneous 1 A=A:=by funext i;simp only [simultaneous,adj,unitL,unit_inv,unitR]
 rw [h,unitL,id_chord]
variable [Euclidean R]
theorem lift_deck (d:∀a b:R,2*a=2*b→a=b)(a b i j:Spin R)(nc:i*j≠j*i)
 (e:adj a i=adj b i)(f:adj a j=adj b j): a=b ∨ a=b*minusOne:=by
 let bank:Bool→Spin R:=fun t=>if t then j else i
 have comm (z:Spin R)(eq:adj a z=adj b z): (b⁻¹*a)*z=z*(b⁻¹*a):=by
   have w:=congrArg (fun x:Spin R=>b⁻¹*x*a) eq
   simpa only [adj,assoc,inv_left,inv_right,inverseL,unitR] using w
 have all:holds bank (b⁻¹*a):=by intro t;cases t;exact comm i e;exact comm j f
 have z:=(irreducible_bank d bank false true nc (b⁻¹*a)).1 all
 rcases (signed_center _).1 z with pos|neg
 · have eq:=congrArg (fun u:Spin R=>b*u) pos
   exact Or.inl (by simpa only [inv_right,unitR] using eq)
 · have eq:=congrArg (fun u:Spin R=>b*u) neg
   exact Or.inr (by simpa only [inv_right] using eq)
theorem lift_binary (d:∀a b:R,2*a=2*b→a=b)(a b i j:Spin R)(nc:i*j≠j*i)
 (e:adj a i=adj b i)(f:adj a j=adj b j): chord a b=0 ∨ chord a b=4:=by
 rcases lift_deck d a b i j nc e f with h|h
 · rw [h];exact Or.inl (id_chord b)
 · rw [h];exact Or.inr (right_chord b)
#print axioms center_endpoint
#print axioms lift_binary
end LQG.Kinematics.DressingDeck
