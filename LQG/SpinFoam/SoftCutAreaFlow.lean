import LQG.SpinFoam.TwistedHalfBandSewing

/- Finite seam parity and cleared physical pressure exponents.
   The area-source spectral flow is analytical in the companion. -/
namespace LQG.SpinFoam.SoftCutAreaFlow
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.TwistedHalfBandSewing

def rIncidence (e : Edge) : Nat :=
  (rFaces.filter (containsEdge e)).length

set_option maxHeartbeats 1000000 in
theorem cutParityIncidence :
    cutEdges.all (fun e => rIncidence e==1)=true ∧
    (rEdges.filter (fun e => !cutEdges.contains e)).all
      (fun e => rIncidence e==2)=true := by decide +kernel

theorem nonzeroEvenTotal (n : Nat) (h : n%2=0) (hp : 0<n) :
    2<=n := by omega

theorem pressurePowers :
    64*288-1=18431 ∧ 64+5=69 ∧ 2*64=128 ∧ 70-69=1 := by decide

#print axioms cutParityIncidence
end LQG.SpinFoam.SoftCutAreaFlow
