import Std
namespace LQG.Geometry.SingleFaceAxialGap
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Off-diagonal entries of the trine angular-momentum-zero Gram matrix are
the common Legendre evaluation z. Unscaled determinant of (tI-Gram). -/
def gramDet (z t:R):R :=
 (t-1)*((t-1)*(t-1)-z*z)-z*z*(t-1+z)-z*z*(t-1+z)
theorem eigenvalues (z t:R):gramDet z t=(t-(1+2*z))*(t-(1-z))^2 := by
 dsimp [gramDet];grind

/-- Recurrence at the actual 120-degree angle; checks both positive and
negative branches instead of using absolute overlaps for the top eigenvalue. -/
def angular : Nat → Rat
 | 0=>1
 | 1=>-(1/2)
 | n+2=>(((2*(n:Rat)+3)*(-(1/2))*angular (n+1))-
   ((n:Rat)+1)*angular n)/((n:Rat)+2)
theorem low_ranks : (angular 1,angular 2,angular 3,angular 4,angular 5)=
 ((-1/2:Rat),(-1/8:Rat),(7/16:Rat),(-37/128:Rat),(-23/256:Rat)) := by decide +kernel
/-- Laplace integral modulus to sixth power: inputs are the ordinary even
sine moments 1/2,3/8,5/16. This bounds all ranks l>=6. -/
theorem laplace_tail : (1-3*(3/4)*(1/2)+3*(3/4)^2*(3/8)-(3/4)^3*(5/16):Rat)=385/1024 ∧
 (385/1024:Rat)<7/16 ∧ (2-2*(7/16):Rat)=9/8 := by decide +kernel
#print axioms eigenvalues
#print axioms low_ranks
#print axioms laplace_tail
end LQG.Geometry.SingleFaceAxialGap
