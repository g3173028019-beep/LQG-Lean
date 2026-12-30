import Std
namespace LQG.Geometry.DipoleAngularRadial
open Lean.Grind
variable {R : Type} [CommRing R]
def charge (n p q:R):R:=p*(p+n-1)+q*(q+n-3)
def free (n k p q:R):R:=2*(k+1)*(k+n-1)-charge n p q
def down (n k p q:R):R:=(k-p)*(k+p+n-1)*(k-q+1)*(k+q+n-2)

/-- Exact Schur radial recursion from [f,f†]=4(E+N) e-tilde on
nonhomogeneous as well as homogeneous multiplets. -/
theorem oscillator (n k p q:R):
 down n (k+1) p q-down n k p q=(2*k+n)*free n k p q := by
 dsimp [down,free,charge]; grind
theorem bottom (n p q:R):down n p p q=0 := by dsimp [down];grind
theorem local_charge (n k p q:R):
 free n k p q-(4*k+2*n-2)=
 (k-p)*(k+p+n-1)+(k-q)*(k+q+n-3) := by
 dsimp [free,charge]; grind

def riseRate (r n p q:R):R:=(r+p-q+2)*(r+p+q+n-1)
def fallRate (r n p:R):R:=r*(r+2*p+n-1)
/-- With r=J-p, these are precisely the continuous dual Hahn diagonal
and squared hop. The squared hop written here is for r to r+1. -/
theorem hahn (r n p q:R):
 riseRate r n p q+fallRate r n p=free n (r+p) p q ∧
 riseRate r n p q*fallRate (r+1) n p=down n (r+p+1) p q := by
 dsimp [riseRate,fallRate,down,free,charge]; constructor <;> grind

/-- Defects of the two traceless degree-two angular tensors differ by
exactly four, with no dependence on the total area K. -/
theorem quadrupole (n:R):
 charge n 2 0=2*n+2 ∧ charge n 1 1=2*n-2 := by
 dsimp [charge]; constructor <;> grind
#print axioms oscillator
#print axioms hahn
end LQG.Geometry.DipoleAngularRadial
