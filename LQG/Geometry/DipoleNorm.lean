import LQG.Geometry.DipoleFaceMatch
import LQG.SpinFoam.EdgeChannelInterval

namespace LQG.Geometry.DipoleNorm
noncomputable section
open Matrix Finset
open LQG.Geometry.DipoleFaceMatch LQG.Geometry.GaussBell
open LQG.Geometry.FaceLengthMatch LQG.Geometry.ALFinite
open LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge

theorem trace_half : Matrix.trace (P n)=2 := by
  unfold P
  rw [←Matrix.trace_mulVecLin_eq,(edge_projection n).trace,true_edge_rank]
  change ((closedRank 1 1 1 1:ℕ):ℂ)=2
  norm_num [closedRank,low,high]

theorem state_norm_sq : star state ⬝ᵥ state=(2:ℂ) := by
  calc
    _ = ∑ p:B×B,star (P n p.1 p.2)*P n p.1 p.2 := by
      change (∑ p:I,star (P n (left p) (right p))*P n (left p) (right p))=_
      exact (basisPair.symm.sum_comp (fun p:I=>star (P n (left p) (right p))*P n (left p) (right p))).symm
    _ = Matrix.trace ((P n)ᴴ*P n) := by
      rw [Fintype.sum_prod_type,Matrix.trace]
      simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
      exact Finset.sum_comm
    _ = Matrix.trace (P n) := by
      rw [show (P n)ᴴ=P n from LQG.SpinFoam.Edge.selfAdjoint n]
      unfold P
      rw [idempotent]
    _ = 2 := trace_half

def normWeight : ℂ := ((Real.sqrt 2)⁻¹:ℝ)
def normalized : I→ℂ := normWeight • state

theorem weight_real : star normWeight=normWeight := by simp [normWeight]
theorem weight_sq : normWeight*(normWeight*2)=1 := by
  have h : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : Real.sqrt 2≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr : (Real.sqrt 2)⁻¹*((Real.sqrt 2)⁻¹*2)=1 := by field_simp [hp] <;> nlinarith
  unfold normWeight
  exact_mod_cast hr

theorem normalized_norm : star normalized ⬝ᵥ normalized=1 := by
  rw [normalized,star_smul,weight_real,smul_dotProduct,dotProduct_smul,state_norm_sq,smul_eq_mul,smul_eq_mul]
  exact weight_sq

theorem normalized_fixed : normalized∈magneticFixed Γ n :=
  (magneticFixed Γ n).smul_mem normWeight state_fixed

theorem normalized_master (κ:ℝ) : shapeMaster Γ n κ pairing*ᵥnormalized=0 := by
  rw [normalized,mulVec_smul,(physical_nonzero_matching κ).2.2,smul_zero]

#print axioms trace_half
#print axioms state_norm_sq
#print axioms normalized_norm
#print axioms normalized_master
end
end LQG.Geometry.DipoleNorm
