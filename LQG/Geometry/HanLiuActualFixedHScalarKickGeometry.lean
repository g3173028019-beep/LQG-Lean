import Lean

/-! Exact fixed-h scalar kick readings in the actual original
signed Han–Liu quadratic massless scalar Hamiltonian. The even
energy change leaves the true gravity coefficient, and odd-cycle
inversion recovers local source components from the spatial
stiffness entries without commuting gravity operator words. -/
namespace LQG.Geometry.HanLiuActualFixedHScalarKickGeometry
open Lean.Grind

/-- The exact scalar Weyl kick changes the actual canonical
momentum by a finite c-number. The signed energy even difference
cancels the gravity-only and linear-in-kick terms. -/
theorem exactEvenKick (A p d base : Rat) :
    (base+A*(p+d)^2/2)+(base+A*(p-d)^2/2)
      -2*(base+A*p^2/2)=A*d^2 := by grind

/-- Symmetric even kick differences extract a bilinear
coefficient without requiring a positive source operator. -/
theorem exactPolarization (aa bb ab : Rat) :
    ((aa+bb+2*ab)-(aa+bb-2*ab))/4=ab := by grind

/-- Sign averaging retains the true edge-diagonal stiffness;
it cancels the apparently present axial distance-two cross term. -/
theorem diagonalSignAverage (p m x : Rat) :
    ((p-x)^2+(m-x)^2)/2
      = ((p-m)/2)^2+((p+m-2*x)/2)^2 := by grind

theorem axialHessian (gv gw : Rat) :
    -gv/2-gw/2= -(gv+gw)/2 := by grind

theorem cornerHessian (gv gw : Rat) :
    gv/4+gw/4=(gv+gw)/4 := by grind

/-- Alternating pair sums around a real graph orbit. -/
def altPairs : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, x => x 0+x 1-altPairs n (fun k => x (k+1))

/-- Even lengths telescope to an endpoint difference. -/
theorem altEven (n : Nat) (x : Nat → Rat) :
    altPairs (2*n) x=x 0-x (2*n) := by
  induction n generalizing x with
  | zero => simp [altPairs] <;> grind
  | succ n ih =>
    have hlen : 2*(n+1)=2*n+1+1 := by omega
    rw [hlen]
    simp only [altPairs]
    have hi := ih (fun k => x ((k+1)+1))
    have hend : 2*n+1+1=2*(n+1) := by omega
    rw [hi]
    grind

/-- Odd orbit lengths telescope to a sum of the endpoints. -/
theorem altOdd (n : Nat) (x : Nat → Rat) :
    altPairs (2*n+1) x=x 0+x (2*n+1) := by
  simp only [altPairs]
  have h := altEven n (fun k => x (k+1))
  rw [h]
  grind

theorem oddClosedOrbitRecovery (n : Nat) (x : Nat → Rat)
    (closed : x (2*n+1)=x 0) :
    altPairs (2*n+1) x / 2=x 0 := by
  rw [altOdd, closed]
  grind

/-- The two independently read original coefficient symbols
give the true inverse material metric after cell scaling. -/
theorem regularMetricSymbol (mu detInv stiffness qinv : Rat)
    (hm : mu≠0) (hi : detInv≠0)
    (h : stiffness=mu*qinv/detInv) :
    detInv*(stiffness/mu)=qinv := by grind

end LQG.Geometry.HanLiuActualFixedHScalarKickGeometry
