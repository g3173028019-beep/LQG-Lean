import LQG.Geometry.VertexJointCharacter
import Mathlib.LinearAlgebra.Trace

namespace LQG.Geometry.VertexJointGaussRank
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.VertexGaugeFlow (net group_gauss_iff)
open LQG.Geometry.HighValenceHaarRank
open LQG.Geometry.VertexGaugeGeometry (endProjector oriented_continuous)
open LQG.Geometry.HighValenceMeasuredSpin (spin_idem)
open LQG.Geometry.VertexAreaGeneral (Side)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexJointAreaSpectrum (joint joint_closed)
open LQG.Geometry.VertexPartitionTensor (tensor3_mul)
open LQG.Geometry.VertexPartitionProjectors (joint_tensor)
open LQG.Geometry.VertexJointCharacter
open LQG.SpinFoam.Edge (admissibleTriple)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem joint_idem (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : joint n sides u d t*joint n sides u d t=joint n sides u d t := by
  rw [joint_tensor,tensor3_mul,spin_idem,spin_idem,spin_idem]

theorem P_range (n:ι→ℕ) (v:SpinBasis n→ℂ) : gauss (geomLegs n) (allProjector n*ᵥv) := (group_gauss_iff n _).mp ((fixed_projection n).map_mem v)

theorem P_fixes (n:ι→ℕ) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : allProjector n*ᵥv=v := (fixed_projection n).map_id v ((group_gauss_iff n v).mpr hv)

def jointSpace (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : Submodule ℂ (SpinBasis n→ℂ) where
  carrier := {v | v∈fixedSpace n ∧ joint n sides u d t*ᵥv=v}
  zero_mem' := ⟨(fixedSpace n).zero_mem,Matrix.mulVec_zero _⟩
  add_mem' hv hw := ⟨(fixedSpace n).add_mem hv.1 hw.1,by rw [Matrix.mulVec_add,hv.2,hw.2]⟩
  smul_mem' z v hv := ⟨(fixedSpace n).smul_mem z hv.1,by rw [Matrix.mulVec_smul,hv.2]⟩

def physicalProjector (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : Mat (SpinBasis n) := joint n sides u d t*allProjector n

theorem physical_projection (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) :
    LinearMap.IsProj (jointSpace n sides u d t) (physicalProjector n sides u d t).mulVecLin := by
  constructor
  · intro v
    change ((joint n sides u d t*allProjector n)*ᵥv)∈fixedSpace n ∧ joint n sides u d t*ᵥ((joint n sides u d t*allProjector n)*ᵥv)=(joint n sides u d t*allProjector n)*ᵥv
    rw [←mulVec_mulVec]
    constructor
    · exact (group_gauss_iff n _).mpr (joint_closed n sides u d t _ (P_range n v))
    · rw [mulVec_mulVec,joint_idem]
  · intro v hv
    change v∈fixedSpace n ∧ joint n sides u d t*ᵥv=v at hv
    change (joint n sides u d t*allProjector n)*ᵥv=v
    have hp : allProjector n*ᵥv=v := (fixed_projection n).map_id v hv.1
    rw [←mulVec_mulVec,hp,hv.2]

theorem P_entry (n:ι→ℕ) (p q:SpinBasis n) : allProjector n p q=∫g:SU2,net n g p q ∂H := by simp only [allProjector,endProjector,false_outgoing]

theorem net_cont (n:ι→ℕ) (p q:SpinBasis n) : Continuous (fun g:SU2=>net n g p q) := by simpa only [false_outgoing] using oriented_continuous n (fun _=>false) p q

theorem trace_integral (n:ι→ℕ) (A:Mat (SpinBasis n)) : (allProjector n*A).trace=∫g:SU2,(net n g*A).trace ∂H := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,P_entry]
  rw [integral_finsetSum (f:=fun p g=>∑q,net n g p q*A q p)]
  · apply sum_congr rfl
    intro p _
    rw [integral_finsetSum (f:=fun q g=>net n g p q*A q p)]
    · simp_rw [integral_mul_const]
    · intro q _;exact ((net_cont n p q).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro p _
    exact (continuous_finsetSum _ (fun q _=>(net_cont n p q).mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def rankFormula (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : ℕ :=
  if admissibleTriple u d t then VertexJointCharacter.multiplicity (sideColor n sides .up) u*VertexJointCharacter.multiplicity (sideColor n sides .down) d*VertexJointCharacter.multiplicity (sideColor n sides .tangent) t else 0

theorem exact_joint_rank (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : Module.finrank ℂ (jointSpace n sides u d t)=rankFormula n sides u d t := by
  exact_mod_cast (show (Module.finrank ℂ (jointSpace n sides u d t):ℂ)=(rankFormula n sides u d t:ℂ) by
    rw [←(physical_projection n sides u d t).trace,Matrix.trace_mulVecLin_eq]
    unfold physicalProjector
    rw [Matrix.trace_mul_comm,trace_integral]
    simp_rw [joint_trace]
    rw [integral_const_mul,triple_mean]
    unfold rankFormula
    by_cases h:admissibleTriple u d t <;> simp [h])

#print axioms physical_projection
#print axioms exact_joint_rank
end
end LQG.Geometry.VertexJointGaussRank
