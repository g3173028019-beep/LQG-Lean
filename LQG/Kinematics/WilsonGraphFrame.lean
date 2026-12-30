import LQG.Kinematics.WilsonGaussOrbitClassification
import LQG.Kinematics.ClosedCarrierDeckGroup
/-! The honest unit quaternion group and oriented walks of a spatial
lattice. For the subsequent orbit criterion every vertex needs an
actual path from its component basepoint, not a privileged maximal
tree or an ordering/diagonalization of the holonomies. -/
namespace LQG.Kinematics.PetalOrientation
universe u v w
open ClosedCarrier
variable {R:Type u} [Lean.Grind.CommRing R]
abbrev Spin (R:Type u) [Lean.Grind.CommRing R]:= {q:Q R // q.norm=1}
namespace Spin
instance : One (Spin R):=⟨⟨Q.eye,Q.norm_eye⟩⟩
instance : Mul (Spin R):=⟨fun p q=>⟨p.val.prod q.val,by rw [Q.norm_prod,p.property,q.property];grind⟩⟩
instance : Inv (Spin R):=⟨fun p=>⟨p.val.bar,by have k:=p.property;dsimp [Q.norm,Q.bar,V.dot,V.neg] at *;grind⟩⟩
instance : Laws (Spin R) where
  assoc p q r:=Subtype.ext (Q.prod_assoc ..)
  unitL p:=Subtype.ext (Q.eyeL _)
  unitR p:=by
    apply Subtype.ext
    change p.val.prod Q.eye=p.val
    apply Q.ext <;> dsimp [Q.eye,Q.prod,V.dot,V.plus,V.zero,V.scale,V.cross] <;> grind
  inverseL p:=Subtype.ext (Q.bar_mul _ p.property)
  inverseR p:=Subtype.ext (Q.mul_bar _ p.property)

variable [Euclidean R] {I:Type v}
theorem residual (cinj:∀a b:R,2*a=2*b→a=b) (A B:I→Spin R):
    (∃h:Spin R,∀i,B i=h*A i*h⁻¹) ↔ Small (fun i=>(A i).val) (fun i=>(B i).val) := by
  rw [←orbit_iff_short cinj]
  constructor
  · rintro ⟨h,eq⟩;exact ⟨h.val,h.property,fun i=>congrArg Subtype.val (eq i)⟩
  · rintro ⟨k,h,eq⟩;exact ⟨⟨k,h⟩,fun i=>Subtype.ext (eq i)⟩
end Spin
structure Graph (V:Type v) (E:Type w) where
  s:E→V
  t:E→V
namespace Graph
variable {V:Type v} {E:Type w}
inductive Walk (Γ:Graph V E):V→V→Type (max v w)
  | nil (x:V):Walk Γ x x
  | forward {x:V} (e:E) (p:Walk Γ x (Γ.s e)):Walk Γ x (Γ.t e)
  | backward {x:V} (e:E) (p:Walk Γ x (Γ.t e)):Walk Γ x (Γ.s e)
variable {Γ:Graph V E}
def gauge (Γ:Graph V E) (g:V→Spin R) (A:E→Spin R) (e:E):Spin R:=g (Γ.s e)*A e*(g (Γ.t e))⁻¹
namespace Walk
def val {i j:V} (A:E→Spin R):Walk Γ i j→Spin R
  | .nil _=>1
  | .forward e p=>val A p*A e
  | .backward e p=>val A p*(A e)⁻¹
theorem covariance (A:E→Spin R) (g:V→Spin R) {i j:V} (p:Walk Γ i j):
    val (Γ.gauge g A) p=g i*val A p*(g j)⁻¹:=by
  induction p with
  | nil=>simp only [val,Laws.unitR,Laws.inverseR]
  | forward e p ih=>simp only [val,ih,gauge,Laws.assoc,inv_left]
  | backward e p ih=>simp only [val,ih,gauge,inv_mul,inv_inv,Laws.assoc,inv_left]
end Walk
end Graph
#print axioms Spin.residual
#print axioms Graph.Walk.covariance
end LQG.Kinematics.PetalOrientation
