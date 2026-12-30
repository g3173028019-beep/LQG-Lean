import LQG.Kinematics.MeridianResidualWilsonProjector
/-! The product-character projection is NOT an artifact of averaging improper
spatial maps. A genuine 90° rotation about the polar axis sends the first
complete loop to the second and the second to the inverse of the first.
Already this cyclic rotation subgroup, and hence the eight proper signed
ambient isometries, give the same projected Wilson state. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def quarter:Symmetry:=make true false true false
theorem actual_quarter {T:Type u} [Lean.Grind.Field T] (p:Point T):
    ambient quarter p=(-p.2.1,p.1,p.2.2):=rfl
theorem orbit_pair (A:Bank R):connectedState A+connectedState (pull quarter A)=productState A:=by
  have a:loop (pull quarter A) false=loop A true:=rfl
  have b:loop (pull quarter A) true=(loop A false)⁻¹:=by unfold loop;rw [inv_mul,inv_inv];rfl
  unfold connectedState;rw [a,b]
  have c:(loop A true*(loop A false)⁻¹).val.tr=((loop A false)⁻¹*loop A true).val.tr:=Q.tr_cyclic ..
  rw [c];exact skein ..
def proper (swap x y:Bool):Symmetry:=make swap x y ((swap.xor x).xor y)
def properSum (f:Bank R→R) (A:Bank R):R:=
  sumBool fun s=>sumBool fun x=>sumBool fun y=>f (pull (proper s x y) A)
theorem right_rotate (s x y:Bool) (A:Bank R):
    pull quarter (pull (proper s x y) A)=pull (proper (!s) y (!x)) A:=by
  funext i;rcases i with ⟨c,d⟩
  cases s <;> cases x <;> cases y <;> cases c <;> cases d <;> rfl
theorem proper_projection (A:Bank R):properSum connectedState A=4*productState A:=by
  have q (x y:Bool):connectedState (pull (proper false x y) A)+connectedState (pull (proper true y (!x)) A)=productState A:=by
    have v:=orbit_pair (pull (proper false x y) A);rw [right_rotate,product_stable] at v;exact v
  have aa:=q false false;have ab:=q false true;have ba:=q true false;have bb:=q true true
  dsimp only [properSum,sumBool];grind
theorem proper_same_as_all (A:Bank R):2*properSum connectedState A=residual connectedState A:=by
  rw [proper_projection,exact_residual];grind
#print axioms orbit_pair
#print axioms proper_projection
#print axioms proper_same_as_all
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
