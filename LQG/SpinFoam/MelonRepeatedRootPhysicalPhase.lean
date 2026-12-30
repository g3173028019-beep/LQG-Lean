import LQG.SpinFoam.MelonRepeatedRootPhaseAlgebra
import LQG.SpinFoam.MelonActualRelativeFrameGraph
import LQG.SpinFoam.MelonCycleHolonomies

/-! On an actual saturated repeated-root internal face, unit eigenvalue
norm eliminates the relative boost term; the complete doubled-spin
return phase is exactly the eigenvalue sign selected by the trace.
Consequently the simultaneous mixed three-negative-pair stratum
cannot hit a triangular chart pole, even though all six physical
face moduli can saturate. This theorem is conditional on actual
saturation; it does not assert that a vertex amplitude saddle exists. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

theorem positive_trace_return_one (γ : ℝ) (x : XY) (e : Internal)
    (hs : ‖returnPhase γ x e‖=1)
    (ht : ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=2) :
    returnPhase γ x e=1 := by
  obtain ⟨W⟩:=saturated_endpoint_match γ x e hs
  have eig := physical_loop_eigen W
  have R : loopEigenvalue W=1 := ClosedTransport.positive_trace_eigenvalue
    (closedMatrix (relativeFaceHolonomy x e)) (chart (x.1.2 e)) (loopEigenvalue W)
    (chart_ne _) eig ht (closed_matrix_det _)
  rw [reduced_face_eigen_phase γ W,R]
  simp [unitValue]

theorem negative_trace_return_neg (γ : ℝ) (x : XY) (e : Internal)
    (hs : ‖returnPhase γ x e‖=1)
    (ht : ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))= -2) :
    returnPhase γ x e= -1 := by
  obtain ⟨W⟩:=saturated_endpoint_match γ x e hs
  have eig := physical_loop_eigen W
  have R : loopEigenvalue W= -1 := ClosedTransport.negative_trace_eigenvalue
    (closedMatrix (relativeFaceHolonomy x e)) (chart (x.1.2 e)) (loopEigenvalue W)
    (chart_ne _) eig ht (closed_matrix_det _)
  rw [reduced_face_eigen_phase γ W,R]
  simp [unitValue]

def physicalPhaseLabels (γ : ℝ) (x : XY) : PhaseLabels :=
  ⟨returnPhase γ x f01,returnPhase γ x f02,returnPhase γ x f03,
    returnPhase γ x f12,returnPhase γ x f13,returnPhase γ x f23⟩

def physicalTraceLabels (x : XY) : PhaseLabels :=
  ⟨ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f01)),
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f02)),
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f03)),
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f12)),
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f13)),
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x f23))⟩

theorem mixed_saturated_no_triangular_resonance (γ : ℝ) (x : XY)
    (hs : ∀e:Internal,‖returnPhase γ x e‖=1)
    (ht : physicalTraceLabels x=⟨2,2,2,-2,-2,-2⟩) :
    let z:=physicalPhaseLabels γ x
    tri0 z= -1 ∧ tri1 z= -1 ∧ tri2 z= -1 ∧ tri3 z= -1 ∧
      quad0 z=1 ∧ quad1 z=1 ∧ quad2 z=1 := by
  have T01:=congrArg PhaseLabels.z01 ht
  have T02:=congrArg PhaseLabels.z02 ht
  have T03:=congrArg PhaseLabels.z03 ht
  have T12:=congrArg PhaseLabels.z12 ht
  have T13:=congrArg PhaseLabels.z13 ht
  have T23:=congrArg PhaseLabels.z23 ht
  have R01:=positive_trace_return_one γ x f01 (hs _) T01
  have R02:=positive_trace_return_one γ x f02 (hs _) T02
  have R03:=positive_trace_return_one γ x f03 (hs _) T03
  have R12:=negative_trace_return_neg γ x f12 (hs _) T12
  have R13:=negative_trace_return_neg γ x f13 (hs _) T13
  have R23:=negative_trace_return_neg γ x f23 (hs _) T23
  simp [physicalPhaseLabels,tri0,tri1,tri2,tri3,quad0,quad1,quad2,
    R01,R02,R03,R12,R13,R23]

#print axioms positive_trace_return_one
#print axioms negative_trace_return_neg
#print axioms mixed_saturated_no_triangular_resonance
end
end LQG.SpinFoam.Melon
