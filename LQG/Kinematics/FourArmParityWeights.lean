import LQG.Kinematics.FourArmExactCubature
/-! The two orderings of a four-arm Wilson loop have a nontrivial overlap.
Their exact *unnormalized* 64-translation Gram matrix is [[64,16],[16,64]].
The even and odd sum square masses are 160 and 96. Thus under independently
Haar-distributed relative links the projected even and odd squared norms
of one loop are 5/8 and 3/8, not the result of treating both orderings
as orthogonal. This file proves the pointwise cubature identities. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Cubature
universe u
open Tetra ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def direct (x y z:Spin R):R:=(x*y⁻¹*z).val.tr
def exchanged (x y z:Spin R):R:=direct z y x
def sq (w:R):R:=w*w
private theorem slide (x y:Spin R):(x*y).val.tr=(y*x).val.tr:=Q.tr_cyclic ..
theorem odd_readout (x y z:Spin R):direct x y z-exchanged x y z=4*V.vol x.val.v y.val.v z.val.v:=by
  change ((x.val.prod y.val.bar).prod z.val).tr-((z.val.prod y.val.bar).prod x.val).tr=_
  rw [Q.three,Q.three];dsimp [Q.bar,V.dot,V.neg,V.cross,V.vol];grind
theorem first_test (x y z:Spin R):sum4 (fun i=>sq (direct (rot i x) y z))=4:=by
  have e (i:Sign):direct (rot i x) y z=(rot i (x*y⁻¹*z)).val.tr:=by
    dsimp only [direct,rot];rw [assoc,assoc,assoc]
  simp only [e,sq,scalar_mass]
theorem second_test (x y z:Spin R):sum4 (fun i=>sq (exchanged (rot i x) y z))=4:=by
  have e (i:Sign):exchanged (rot i x) y z=(rot i (x*(z*y⁻¹))).val.tr:=by
    change ((z*y⁻¹)*(rot i x)).val.tr=_
    rw [slide];unfold rot;rw [assoc]
  simp only [e,sq,scalar_mass]
theorem diagonal (x y z:Spin R):
    sum64 (fun a b c=>sq (direct a b c)) x y z=64 ∧
    sum64 (fun a b c=>sq (exchanged a b c)) x y z=64:=by
  dsimp only [sum64];simp only [first_test,second_test,sum_const];constructor <;> grind
private theorem linear4 (f g h:Sign→R) (d:R):
    sum4 (fun x=>f x+g x+d*h x)=sum4 f+sum4 g+d*sum4 h:=by unfold sum4;grind
theorem linear64 (f g h:Spin R→Spin R→Spin R→R) (d:R) (x y z:Spin R):
    sum64 (fun a b c=>f a b c+g a b c+d*h a b c) x y z=
      sum64 f x y z+sum64 g x y z+d*sum64 h x y z:=by simp only [sum64,linear4]
theorem odd_weight (x y z:Spin R):sum64 (fun a b c=>sq (direct a b c-exchanged a b c)) x y z=96:=by
  have q (a b c:Spin R):sq (direct a b c-exchanged a b c)=16*tripleSq a b c:=by
    rw [odd_readout];dsimp only [sq,tripleSq];grind
  simp only [q,sum64,sum_scale]
  change 16*sum64 tripleSq x y z=96
  rw [oriented_mass];grind
theorem offdiag_twice (x y z:Spin R):2*sum64 (fun a b c=>direct a b c*exchanged a b c) x y z=32:=by
  have d:=odd_weight x y z
  have e (a b c:Spin R):sq (direct a b c-exchanged a b c)=
      sq (direct a b c)+sq (exchanged a b c)+(-2)*(direct a b c*exchanged a b c):=by unfold sq;grind
  simp only [e,linear64,(diagonal x y z).1,(diagonal x y z).2] at d;grind
theorem offdiag (cinj:∀a b:R,2*a=2*b→a=b) (x y z:Spin R):
    sum64 (fun a b c=>direct a b c*exchanged a b c) x y z=16:=
  cinj _ _ (by have h:=offdiag_twice x y z;grind)
theorem even_weight (x y z:Spin R):sum64 (fun a b c=>sq (direct a b c+exchanged a b c)) x y z=160:=by
  have e (a b c:Spin R):sq (direct a b c+exchanged a b c)=
      sq (direct a b c)+sq (exchanged a b c)+2*(direct a b c*exchanged a b c):=by unfold sq;grind
  simp only [e,linear64,(diagonal x y z).1,(diagonal x y z).2,offdiag_twice];grind
#print axioms diagonal
#print axioms odd_weight
#print axioms offdiag
#print axioms even_weight
end LQG.Kinematics.PetalOrientation.ArmReflection.Cubature
