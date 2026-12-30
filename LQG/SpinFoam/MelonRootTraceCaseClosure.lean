import LQG.SpinFoam.MelonMixedTraceGraph
import LQG.SpinFoam.MelonMixedStratumExample

/-! Translate the nilpotent third-node table back into determinant-one
trace-two node matrices and their actual pairwise relative traces.
This closes all possible numbers of negative mutual trace edges in
the sign-normalized four-node repeated-root locus once one is
negative. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem nilpotent_part_injective (A B : Mat K)
    (h : nilpotentPart A=nilpotentPart B) : A=B := by
  apply mat_ext
  · have H:=congrArg Mat.a h
    simp only [nilpotentPart,shifted] at H
    grind
  · have H:=congrArg Mat.b h
    exact H
  · have H:=congrArg Mat.c h
    exact H
  · have H:=congrArg Mat.d h
    simp only [nilpotentPart,shifted] at H
    grind

theorem nilpotent_part_identity : nilpotentPart (matId:Mat K)=matZero := by
  apply mat_ext <;> simp only [nilpotentPart,shifted,matId,matZero,scalarMat] <;> grind

theorem normalized_mixed_root_cases (A B C : Mat K)
    (trA : tr A=2) (trB : tr B=2) (trC : tr C=2)
    (dA : det A=1) (dB : det B=1) (dC : det C=1)
    (h4 : (4:K)≠0) (AB : tr (matMul A (adjugate B))= -2) :
    ((tr (matMul A (adjugate C))=2 ∧ tr (matMul B (adjugate C))=2)→C=matId) ∧
      ((tr (matMul A (adjugate C))=2 ∧ tr (matMul B (adjugate C))= -2)→C=A) ∧
      ((tr (matMul A (adjugate C))= -2 ∧ tr (matMul B (adjugate C))=2)→C=B) ∧
      ((tr (matMul A (adjugate C))= -2 ∧ tr (matMul B (adjugate C))= -2)→
        ∃z w:Vec K,∃a:K,wedge z w≠0 ∧ a^2= -4 ∧
          applyMat (nilpotentPart A) z=(0,0) ∧ applyMat (nilpotentPart A) w=z ∧
          applyMat (nilpotentPart B) z=smul 4 w ∧ applyMat (nilpotentPart B) w=(0,0) ∧
          applyMat (nilpotentPart C) z=combine z w a 4 ∧
          applyMat (nilpotentPart C) w=combine z w 1 (-a)) := by
  have NAB:=trace_relative_nilpotent_pair A B trA trB
  have NAC:=trace_relative_nilpotent_pair A C trA trC
  have NBC:=trace_relative_nilpotent_pair B C trB trC
  have NQ : tr (matMul (nilpotentPart A) (nilpotentPart B))=4 := by grind
  have N0 : nilpotentPart A≠matZero := by
    intro E
    rw [E] at NQ
    simp only [tr,matMul,matZero,scalarMat] at NQ
    exact h4 (by grind)
  have NA:=(trace_two_nilpotent A trA dA).1
  have NB:=(trace_two_nilpotent B trB dB).1
  have NC:=(trace_two_nilpotent C trC dC).1
  have TC:=(trace_two_nilpotent C trC dC).2.1
  obtain ⟨one,two,three⟩:=third_pair_table (nilpotentPart A) (nilpotentPart B)
    (nilpotentPart C) N0 NA NB NC TC h4 NQ
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨AC,BC⟩
    have H:=one ⟨by grind,by grind⟩
    rw [←nilpotent_part_identity] at H
    exact nilpotent_part_injective C matId H
  · rintro ⟨AC,BC⟩
    exact nilpotent_part_injective C A (two ⟨by grind,by grind⟩)
  · rintro ⟨AC,BC⟩
    exact nilpotent_part_injective C B (three ⟨by grind,by grind⟩)
  · rintro ⟨AC,BC⟩
    exact mixed_three_negative_pairs A B C trA trB trC dA dB dC h4 AB AC BC

#print axioms nilpotent_part_injective
#print axioms normalized_mixed_root_cases
end LQG.SpinFoam.ClosedTransport
