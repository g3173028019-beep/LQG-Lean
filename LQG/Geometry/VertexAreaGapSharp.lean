import LQG.Geometry.VertexAreaGap
import LQG.Geometry.VertexAreaAdmissible

namespace LQG.Geometry.VertexAreaGapSharp
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.VertexAreaGeneral (Side area)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.HighValenceFusionPaths (labels)
open LQG.Geometry.HighValenceAdmissibility (admissibleOutput largest)
open LQG.Geometry.HighValenceMeasuredSpin (casReal)
open LQG.Geometry.VertexJointAreaSpectrum (areaValue)
open LQG.Geometry.VertexAreaAdmissible (admissibleSector attained_area)
open LQG.SpinFoam.Edge (admissibleTriple)

def sampleSpin : Fin 2→ℕ := fun _=>1
def sampleSides : Fin 2→Side := fun i=>if i=0 then .up else .tangent

theorem card_up : (sideSet sampleSides .up).card=1 := by decide
theorem card_down : (sideSet sampleSides .down).card=0 := by decide
theorem card_tangent : (sideSet sampleSides .tangent).card=1 := by decide

theorem side_labels (s:Side) : labels (sideColor sampleSpin sampleSides s)=List.replicate (sideSet sampleSides s).card 1 := by
  unfold labels
  change (List.map (fun _ : LQG.Geometry.LegSubsetLift.Selected (sideSet sampleSides s)=>1) _)=_
  simp [Finset.length_toList,Fintype.card_coe]

theorem labels_up : labels (sideColor sampleSpin sampleSides .up)=[1] := by rw [side_labels,card_up];rfl
theorem labels_down : labels (sideColor sampleSpin sampleSides .down)=[] := by rw [side_labels,card_down];rfl
theorem labels_tangent : labels (sideColor sampleSpin sampleSides .tangent)=[1] := by rw [side_labels,card_tangent];rfl

def u:SideTop sampleSpin sampleSides .up := ⟨1,by simp [labels_up]⟩
def d:SideTop sampleSpin sampleSides .down := ⟨0,by simp [labels_down]⟩
def t:SideTop sampleSpin sampleSides .tangent := ⟨1,by simp [labels_tangent]⟩

theorem sample_admissible : admissibleSector sampleSpin sampleSides u d t := by
  change admissibleTriple 1 0 1 ∧ admissibleOutput (labels (sideColor sampleSpin sampleSides .up)) 1 ∧ admissibleOutput (labels (sideColor sampleSpin sampleSides .down)) 0 ∧ admissibleOutput (labels (sideColor sampleSpin sampleSides .tangent)) 1
  rw [labels_up,labels_down,labels_tangent]
  norm_num [admissibleTriple,admissibleOutput,largest]

theorem gap_attained (κ:ℝ) : ∃v:SpinBasis sampleSpin→ℂ,v≠0 ∧ gauss (geomLegs sampleSpin) v ∧ area κ sampleSpin sampleSides*ᵥv=(κ*Real.sqrt 3/4:ℝ) •v := by
  obtain ⟨v,hn,hg,_,ha⟩:=attained_area κ sampleSpin sampleSides u d t sample_admissible
  have he:areaValue κ u d t=κ*Real.sqrt 3/4 := by
    change areaValue κ 1 0 1=κ*Real.sqrt 3/4
    have hrad:2*casReal 1+2*casReal 0-casReal 1=3/4 := by norm_num [casReal]
    rw [areaValue,hrad,Real.sqrt_div (by norm_num : 0 ≤ (3:ℝ))]
    norm_num
    ring
  refine ⟨v,hn,hg,?_⟩
  rw [he] at ha
  exact ha

#print axioms gap_attained
end
end LQG.Geometry.VertexAreaGapSharp
