import LQG.Geometry.VertexAreaExactSupport
import Mathlib.LinearAlgebra.Trace

namespace LQG.Geometry.VertexAreaMultiplicity
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.VertexAreaGeneral (Side area)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexJointAreaSpectrum
open LQG.Geometry.VertexJointGaussRank
open LQG.Geometry.VertexAreaExactSupport (joint_extract)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

abbrev Sector (n:ι→ℕ) (sides:ι→Side) := SideTop n sides .up × (SideTop n sides .down × SideTop n sides .tangent)

def sectorArea (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (s:Sector n sides) : ℝ := areaValue κ s.1 s.2.1 s.2.2

def physicalBlock (n:ι→ℕ) (sides:ι→Side) (s:Sector n sides) := physicalProjector n sides s.1 s.2.1 s.2.2

def select (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) : Finset (Sector n sides) := univ.filter (fun s=>sectorArea κ n sides s=lam)

def areaSpace (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) : Submodule ℂ (SpinBasis n→ℂ) where
  carrier := {v | gauss (geomLegs n) v ∧ area κ n sides*ᵥv=(lam:ℂ) •v}
  zero_mem' := ⟨fun _=>Matrix.mulVec_zero _,by simp⟩
  add_mem' hv hw := ⟨fun a=>by rw [Matrix.mulVec_add,hv.1 a,hw.1 a,add_zero],by rw [Matrix.mulVec_add,hv.2,hw.2,smul_add]⟩
  smul_mem' z v hv := ⟨fun a=>by rw [Matrix.mulVec_smul,hv.1 a,smul_zero],by rw [Matrix.mulVec_smul,hv.2,smul_comm z (lam:ℂ)]⟩

theorem excluded_block_zero (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) (s:Sector n sides) (v:SpinBasis n→ℂ) (hv:v∈areaSpace κ lam n sides) (hne:sectorArea κ n sides s≠lam) : joint n sides s.1 s.2.1 s.2.2*ᵥv=0 := by
  have hg : gauss (geomLegs n) v := hv.1
  have he : area κ n sides*ᵥv=(lam:ℂ) •v := hv.2
  have h:=congrArg (fun w=>joint n sides s.1 s.2.1 s.2.2*ᵥw) he
  rw [actual_area_resolution κ n sides v hg,joint_extract n sides s.1 s.2.1 s.2.2 v (fun u d t=>(areaValue κ u d t:ℂ)),Matrix.mulVec_smul] at h
  by_contra hz
  have hsc := smul_left_injective ℂ hz h
  apply hne
  change areaValue κ s.1 s.2.1 s.2.2=lam
  exact_mod_cast hsc

theorem block_range (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) (s:Sector n sides) (hs:sectorArea κ n sides s=lam) (v:SpinBasis n→ℂ) : physicalBlock n sides s*ᵥv∈areaSpace κ lam n sides := by
  unfold physicalBlock physicalProjector
  rw [←mulVec_mulVec]
  have hg:=P_range n v
  refine ⟨joint_closed n sides s.1 s.2.1 s.2.2 _ hg,?_⟩
  have he:=area_joint κ n sides s.1 s.2.1 s.2.2 _ hg
  change areaValue κ s.1 s.2.1 s.2.2=lam at hs
  rwa [hs] at he

theorem triple_sum (n:ι→ℕ) (sides:ι→Side) : (∑s:Sector n sides,joint n sides s.1 s.2.1 s.2.2)=1 := by
  rw [Fintype.sum_prod_type (f:=fun s:Sector n sides=>joint n sides s.1 s.2.1 s.2.2)]
  simp_rw [Fintype.sum_prod_type]
  exact joint_sum n sides

def areaProjector (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) := ∑s∈select κ lam n sides,physicalBlock n sides s

theorem area_projection (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) : LinearMap.IsProj (areaSpace κ lam n sides) (areaProjector κ lam n sides).mulVecLin := by
  constructor
  · intro v
    change (∑s∈select κ lam n sides,physicalBlock n sides s)*ᵥv∈areaSpace κ lam n sides
    rw [sum_mulVec]
    apply Submodule.sum_mem
    intro s hs
    exact block_range κ lam n sides s (mem_filter.mp hs).2 v
  · intro v hv
    change (∑s∈select κ lam n sides,physicalBlock n sides s)*ᵥv=v
    rw [sum_mulVec]
    have hP : LQG.Geometry.HighValenceHaarRank.allProjector n*ᵥv=v := P_fixes n v hv.1
    simp only [physicalBlock,physicalProjector,←mulVec_mulVec,hP]
    unfold select
    rw [sum_filter]
    have he (s:Sector n sides) : (if sectorArea κ n sides s=lam then joint n sides s.1 s.2.1 s.2.2*ᵥv else 0)=joint n sides s.1 s.2.1 s.2.2*ᵥv := by
      by_cases hs:sectorArea κ n sides s=lam
      · simp only [if_pos hs]
      · rw [if_neg hs,excluded_block_zero κ lam n sides s v hv hs]
    simp_rw [he]
    rw [←sum_mulVec,triple_sum,one_mulVec]

theorem exact_area_multiplicity (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) : Module.finrank ℂ (areaSpace κ lam n sides)=∑s∈select κ lam n sides,rankFormula n sides s.1 s.2.1 s.2.2 := by
  exact_mod_cast (show (Module.finrank ℂ (areaSpace κ lam n sides):ℂ)=((∑s∈select κ lam n sides,rankFormula n sides s.1 s.2.1 s.2.2:ℕ):ℂ) by
    rw [←(area_projection κ lam n sides).trace,Matrix.trace_mulVecLin_eq]
    unfold areaProjector
    rw [Matrix.trace_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    rw [←exact_joint_rank]
    have h:=(physical_projection n sides s.1 s.2.1 s.2.2).trace
    rw [Matrix.trace_mulVecLin_eq] at h
    exact h)

#print axioms area_projection
#print axioms exact_area_multiplicity
end
end LQG.Geometry.VertexAreaMultiplicity
