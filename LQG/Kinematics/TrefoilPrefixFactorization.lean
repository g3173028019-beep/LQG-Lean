import LQG.Kinematics.TrefoilFluxMonodromy
/-! Exact fiber coordinates for the six-link knotted graph. Five freely
chosen prefix holonomies and one coarse lap reconstruct all six edges;
the sixth terminal pulse acts at the physical basepoint and is NOT an
extra independent Haar conjugation. -/
namespace LQG.Kinematics.Trefoil.Fine
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
def fromPrefix (P:Fin 5→G) (m:G) (i:Fin 6):G:=match i.val with
  | 0=>P 0 | 1=>(P 0)⁻¹*P 1 | 2=>(P 1)⁻¹*P 2 | 3=>(P 2)⁻¹*P 3
  | 4=>(P 3)⁻¹*P 4 | _=>(P 4)⁻¹*m
def edgePrefix (A:Fin 6→G) (i:Fin 5):G:=match i.val with
  | 0=>A 0 | 1=>A 0*A 1 | 2=>A 0*A 1*A 2 | 3=>A 0*A 1*A 2*A 3 | _=>A 0*A 1*A 2*A 3*A 4
theorem coarse (P:Fin 5→G) (m:G):lap (fromPrefix P m)=m:=by
  rw [product_lap];change P 0*(((P 0)⁻¹*P 1)*(((P 1)⁻¹*P 2)*(((P 2)⁻¹*P 3)*(((P 3)⁻¹*P 4)*((P 4)⁻¹*m)))))=m
  simp only [assoc,inv_right,inverseR,unitL]
theorem actual_partial (P:Fin 5→G) (m:G):edgePrefix (fromPrefix P m)=P:=by
  funext i;have k:i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4:=by omega
  rcases k with e|e|e|e|e
  · have hi:i=(0:Fin 5):=Fin.ext e
    subst i;change P 0=P 0; rfl
  · have hi:i=(1:Fin 5):=Fin.ext e
    subst i;change P 0 * ((P 0)⁻¹ * P 1)=P 1; simp only [assoc,inv_right]
  · have hi:i=(2:Fin 5):=Fin.ext e
    subst i;change P 0 * ((P 0)⁻¹ * P 1) * ((P 1)⁻¹ * P 2)=P 2; simp only [assoc,inv_right]
  · have hi:i=(3:Fin 5):=Fin.ext e
    subst i;change P 0 * ((P 0)⁻¹ * P 1) * ((P 1)⁻¹ * P 2) * ((P 2)⁻¹ * P 3)=P 3; simp only [assoc,inv_right]
  · have hi:i=(4:Fin 5):=Fin.ext e
    subst i;change P 0 * ((P 0)⁻¹ * P 1) * ((P 1)⁻¹ * P 2) * ((P 2)⁻¹ * P 3) * ((P 3)⁻¹ * P 4)=P 4; simp only [assoc,inv_right]
theorem invert (A:Fin 6→G):fromPrefix (edgePrefix A) (lap A)=A:=by
  funext i;have k:i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5:=by omega
  rcases k with e|e|e|e|e|e
  · have hi:i=(0:Fin 6):=Fin.ext e
    subst i; change A 0=A 0; rfl
  · have hi:i=(1:Fin 6):=Fin.ext e
    subst i; change (A 0)⁻¹ * (A 0 * A 1)=A 1; simp only [inv_mul,assoc,inv_left]
  · have hi:i=(2:Fin 6):=Fin.ext e
    subst i; change (A 0 * A 1)⁻¹ * (A 0 * A 1 * A 2)=A 2; simp only [inv_mul,assoc,inv_left]
  · have hi:i=(3:Fin 6):=Fin.ext e
    subst i; change (A 0 * A 1 * A 2)⁻¹ * (A 0 * A 1 * A 2 * A 3)=A 3; simp only [inv_mul,assoc,inv_left]
  · have hi:i=(4:Fin 6):=Fin.ext e
    subst i; change (A 0 * A 1 * A 2 * A 3)⁻¹ * (A 0 * A 1 * A 2 * A 3 * A 4)=A 4; simp only [inv_mul,assoc,inv_left]
  · have hi:i=(5:Fin 6):=Fin.ext e
    subst i; change (A 0 * A 1 * A 2 * A 3 * A 4)⁻¹ * lap A=A 5;rw [product_lap]; simp only [inv_mul,assoc,inv_left]
def transported (x k:G):G:=x*k*x⁻¹
theorem actual_pulses (P:Fin 5→G) (k m:G):lap (netPulse k (fromPrefix P m))=
    transported (P 0) k*(transported (P 1) k⁻¹*(transported (P 2) k*
    (transported (P 3) k⁻¹*(transported (P 4) k*(m*k⁻¹))))):=by
  rw [product_lap]
  change (P 0*k⁻¹⁻¹)*(((P 0)⁻¹*P 1*k⁻¹)*(((P 1)⁻¹*P 2*k⁻¹⁻¹)*(((P 2)⁻¹*P 3*k⁻¹)*
    (((P 3)⁻¹*P 4*k⁻¹⁻¹)*((P 4)⁻¹*m*k⁻¹)))))=_
  simp only [transported,inv_inv,assoc]
#print axioms actual_partial
#print axioms invert
#print axioms actual_pulses
end LQG.Kinematics.Trefoil.Fine
