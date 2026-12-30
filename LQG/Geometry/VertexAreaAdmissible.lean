import LQG.Geometry.VertexJointGaussRank
import LQG.Geometry.HighValenceAdmissibility

namespace LQG.Geometry.VertexAreaAdmissible
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.VertexGaugeFlow (group_gauss_iff)
open LQG.Geometry.VertexAreaGeneral (Side area)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexJointAreaSpectrum (joint areaValue area_joint)
open LQG.Geometry.VertexJointCharacter (multiplicity)
open LQG.Geometry.VertexJointGaussRank
open LQG.Geometry.HighValenceHaarRank (fixedSpace)
open LQG.Geometry.HighValenceFusionPaths (labels paths)
open LQG.Geometry.HighValenceAdmissibility (admissibleOutput paths_iff)
open LQG.SpinFoam.Edge (admissibleTriple)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem side_nonzero (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:ℕ) : 0<VertexJointCharacter.multiplicity (sideColor n sides s) c ↔ admissibleOutput (labels (sideColor n sides s)) c := by unfold VertexJointCharacter.multiplicity;rw [List.count_pos_iff,paths_iff]

def admissibleSector (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : Prop :=
  admissibleTriple u d t ∧ admissibleOutput (labels (sideColor n sides .up)) u ∧ admissibleOutput (labels (sideColor n sides .down)) d ∧ admissibleOutput (labels (sideColor n sides .tangent)) t

theorem rank_pos_iff (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) :
    0<Module.finrank ℂ (jointSpace n sides u d t) ↔ admissibleSector n sides u d t := by
  rw [exact_joint_rank]
  unfold rankFormula admissibleSector
  by_cases h:admissibleTriple u d t
  · rw [if_pos h]
    have hmul (a b:ℕ) : 0<a*b ↔ 0<a ∧ 0<b := by simp only [Nat.pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]
    simp only [h,true_and,hmul,side_nonzero,and_assoc]
  · simp [h]

theorem realized_sector_iff (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) :
    (∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ joint n sides u d t*ᵥv=v) ↔ admissibleSector n sides u d t := by
  rw [←rank_pos_iff,Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨v,hne,hg,hj⟩
    let z:jointSpace n sides u d t:=⟨v,show v∈fixedSpace n ∧ joint n sides u d t*ᵥv=v from ⟨(group_gauss_iff n v).mpr hg,hj⟩⟩
    refine ⟨z,?_⟩
    intro hz
    apply hne
    exact congrArg Subtype.val hz
  · rintro ⟨v,hv⟩
    have hp : (v:SpinBasis n→ℂ)∈fixedSpace n ∧ joint n sides u d t*ᵥv.val=v.val := v.property
    refine ⟨v.val,fun h=>hv (Subtype.ext h),(group_gauss_iff n v.val).mp hp.1,hp.2⟩

theorem attained_area (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) (hadm:admissibleSector n sides u d t) :
    ∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ joint n sides u d t*ᵥv=v ∧ area κ n sides*ᵥv=(areaValue κ u d t:ℂ) •v := by
  obtain ⟨v,hn,hg,hj⟩:=(realized_sector_iff n sides u d t).mpr hadm
  refine ⟨v,hn,hg,hj,?_⟩
  have h:=area_joint κ n sides u d t v hg
  simpa only [hj] using h

#print axioms rank_pos_iff
#print axioms realized_sector_iff
#print axioms attained_area
end
end LQG.Geometry.VertexAreaAdmissible
