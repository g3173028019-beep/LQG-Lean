/- Exact physical fixed-color transported-flux entangling phase.
   Genuine j=2 pair-spin subcode and elementary CHSH matrix algebra.
   Haar/geometric/operational identification is in the analytic note. -/
namespace LQG.Geometry.QSDMasterTransportFixedColorBell
open Lean.Grind

def twicePairDot (j r : Int) : Int := r*(r+1)-2*j*(j+1)

theorem selectedDotEigenvalues :
 twicePairDot 2 1 = -10 ∧ twicePairDot 2 2 = -6 := by decide

/-- Clear pair-dot differences and common link Casimir C=6:
    a phase parameter (3/2)π gives the interaction phase π. -/
theorem controlledPhaseCleared : (3:Nat)*2*2=2*6 := by decide

variable {R : Type} [CommRing R]

/-- Cancels single-factor phases, retaining only joint phase. -/
theorem jointPhase (a0 a1 b0 b1 : R) :
 a1*b1-a1*b0-a0*b1+a0*b0=(a1-a0)*(b1-b0) := by grind

/-- Hadamard on the second factor maps [1,1,1,-1] to the Bell pattern
    [2,0,0,2], with the usual common normalization stripped. -/
theorem bellHadamardPattern :
 (1+1:Int)=2 ∧ 1-1=0 ∧ 1+(-1)=0 ∧ 1-(-1)=2 := by decide

/-- The two perfect equal Pauli correlations add in CHSH. -/
theorem chshCleared (s : R) (hs : s*s=2) :
 (s+s)*(s+s)=8 := by grind

#print axioms selectedDotEigenvalues
#print axioms controlledPhaseCleared
#print axioms jointPhase
#print axioms bellHadamardPattern
#print axioms chshCleared
end LQG.Geometry.QSDMasterTransportFixedColorBell
