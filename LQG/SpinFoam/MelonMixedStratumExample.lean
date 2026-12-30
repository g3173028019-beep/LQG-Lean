import LQG.SpinFoam.MelonMixedParabolicStrata
import LQG.SpinFoam.MelonCycleSyndrome

/-! An explicit nonempty simultaneous parabolic stratum over any
field with a square root of -1 and characteristic not dividing 4.
All six relative matrices have repeated noncentral eigenvalues.
The three edges attached to the normalized root have +1 eigenphase,
the other three −1. The corresponding physical sign syndrome has
every triangle negative and every square positive. Thus full local
modulus saturation need not produce even one triangular cut pole. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def mixedA : Mat K := ⟨1,1,0,1⟩
def mixedB : Mat K := ⟨1,0,4,1⟩
def mixedC (a : K) : Mat K := ⟨1+a,1,4,1-a⟩

theorem mixed_det_trace (a : K) (h : a^2= -4) :
    det (mixedA:Mat K)=1 ∧ tr (mixedA:Mat K)=2 ∧
    det (mixedB:Mat K)=1 ∧ tr (mixedB:Mat K)=2 ∧
    det (mixedC a)=1 ∧ tr (mixedC a)=2 := by
  simp only [mixedA,mixedB,mixedC,det,tr]
  grind

theorem mixed_relative_trace (a : K) (h : a^2= -4) :
    tr (matMul (mixedA:Mat K) (adjugate mixedB))= -2 ∧
    tr (matMul (mixedA:Mat K) (adjugate (mixedC a)))= -2 ∧
    tr (matMul (mixedB:Mat K) (adjugate (mixedC a)))= -2 := by
  simp only [mixedA,mixedB,mixedC,matMul,adjugate,tr]
  grind

theorem mixed_node_noncentral (a : K) (h4 : (4:K)≠0) :
    (mixedA:Mat K)≠scalarMat 1 ∧ (mixedB:Mat K)≠scalarMat 1 ∧
      mixedC a≠scalarMat 1 := by
  constructor
  · intro H
    have E:=congrArg Mat.b H
    exact Field.zero_ne_one (by simpa only [mixedA,scalarMat] using E.symm)
  · constructor
    · intro H
      have E:=congrArg Mat.c H
      exact h4 E
    · intro H
      have E:=congrArg Mat.b H
      exact Field.zero_ne_one (by simpa only [mixedC,scalarMat] using E.symm)

theorem negative_relative_not_central (A B : Mat K) (h4 : (4:K)≠0)
    (trA : tr A=2) (trB : tr B=2) (dB : det B=1)
    (hn : tr (matMul A (adjugate B))= -2) :
    matMul A (adjugate B)≠scalarMat (-1) := by
  intro H
  have E := congrArg (fun M:Mat K=>matMul M B) H
  rw [mat_mul_assoc,adjugate_left_inverse B dB,mat_id_right] at E
  have T:=congrArg tr E
  simp only [matMul,scalarMat,tr] at T
  unfold tr at trA trB
  apply h4
  grind

theorem negative_pair_not_positive_central (A B : Mat K)
    (h4 : (4:K)≠0) (h : tr (matMul A (adjugate B))= -2) :
    matMul A (adjugate B)≠scalarMat 1 := by
  intro E
  rw [E] at h
  simp only [tr,scalarMat] at h
  apply h4
  grind

theorem mixed_no_common_positive_eigenline (z : Vec K) (h4 : (4:K)≠0)
    (hA : applyMat (mixedA:Mat K) z=z) (hB : applyMat (mixedB:Mat K) z=z) :
    z=(0,0) := by
  have A:=congrArg Prod.fst hA
  have B:=congrArg Prod.snd hB
  simp only [applyMat,mixedA,mixedB] at A B
  apply Prod.ext <;> grind

/-- Every algebraically closed characteristic-zero field supports
the explicit mixed stratum; the square-root input is the usual i. -/
theorem mixed_stratum_exists (ι : K) (hi : ι^2= -1) (h4 : (4:K)≠0) :
    ∃A B C:Mat K,det A=1 ∧ det B=1 ∧ det C=1 ∧
      tr A=2 ∧ tr B=2 ∧ tr C=2 ∧
      tr (matMul A (adjugate B))= -2 ∧
      tr (matMul A (adjugate C))= -2 ∧
      tr (matMul B (adjugate C))= -2 ∧
      A≠scalarMat 1 ∧ B≠scalarMat 1 ∧ C≠scalarMat 1 := by
  let a:=2*ι
  have h:a^2= -4 := by unfold a;grind
  obtain ⟨DA,TA,DB,TB,DC,TC⟩:=mixed_det_trace a h
  obtain ⟨AB,AC,BC⟩:=mixed_relative_trace a h
  obtain ⟨NA,NB,NC⟩:=mixed_node_noncentral a h4
  exact ⟨mixedA,mixedB,mixedC a,DA,DB,DC,TA,TB,TC,AB,AC,BC,NA,NB,NC⟩

#print axioms mixed_det_trace
#print axioms mixed_relative_trace
#print axioms negative_relative_not_central
#print axioms mixed_no_common_positive_eigenline
#print axioms mixed_stratum_exists
end LQG.SpinFoam.ClosedTransport

namespace LQG.SpinFoam.BulkParity

def mixedTraceSigns : InternalBits := ⟨false,false,false,true,true,true⟩

theorem mixed_trace_cycle_pattern :
    (readSyndrome mixedTraceSigns)=⟨true,true,true⟩ ∧
    actualTest mixedTraceSigns 0=true ∧ actualTest mixedTraceSigns 1=true ∧
    actualTest mixedTraceSigns 2=true ∧ actualTest mixedTraceSigns 3=true ∧
    actualTest mixedTraceSigns 4=false ∧ actualTest mixedTraceSigns 5=false ∧
    actualTest mixedTraceSigns 6=false := by decide

theorem mixed_trace_only_square_poles :
    zeroTests (readSyndrome mixedTraceSigns)=[4,5,6] := by decide

#print axioms mixed_trace_cycle_pattern
#print axioms mixed_trace_only_square_poles
end LQG.SpinFoam.BulkParity
