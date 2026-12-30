import LQG.Geometry.CGChannelFlux

namespace LQG.Geometry.CGMeasuredProjectors
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.SpinFoam.Edge (PairIndex Channel Coupled sizeAt)
open LQG.Geometry.CGPhysicalDecomposition
open LQG.Geometry.CGChannelUnitary (channels_orthogonal)
open LQG.Geometry.CGChannelFlux

def projector (a b:ℕ) (k:Channel a b) := channelMat a b k*(channelMat a b k)ᴴ

theorem projector_positive (a b:ℕ) (k:Channel a b) : 0≤projector a b k := (Matrix.posSemidef_self_mul_conjTranspose (channelMat a b k)).nonneg

theorem projector_herm (a b:ℕ) (k:Channel a b) : (projector a b k)ᴴ=projector a b k := by simp [projector,conjTranspose_mul]

theorem projector_idempotent (a b:ℕ) (k:Channel a b) : projector a b k*projector a b k=projector a b k := by
  unfold projector
  rw [Matrix.mul_assoc (channelMat a b k) _ _,←Matrix.mul_assoc ((channelMat a b k)ᴴ) _ _,channel_isometry,Matrix.one_mul]

theorem projector_off (a b:ℕ) (k l:Channel a b) (hne:k≠l) : projector a b k*projector a b l=0 := by
  unfold projector
  rw [Matrix.mul_assoc (channelMat a b k) _ _,←Matrix.mul_assoc ((channelMat a b k)ᴴ) _ _,channels_orthogonal k l hne _ _ (channel_intertwines a b k) (channel_intertwines a b l),Matrix.zero_mul,Matrix.mul_zero]

theorem projector_trace (a b:ℕ) (k:Channel a b) : (projector a b k).trace=(sizeAt a b k+1:ℂ) := by
  unfold projector
  rw [Matrix.trace_mul_comm,channel_isometry,Matrix.trace_one,Fintype.card_fin]
  push_cast;rfl

theorem projector_sum (a b:ℕ) : (∑k:Channel a b,projector a b k)=1 := by
  ext p q
  simp only [Matrix.sum_apply,projector,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have h := congrArg (fun A=>A p q) (coupling_right a b)
  change (∑u:Coupled a b,coupling a b p u*star (coupling a b q u))=_ at h
  let F (k:Channel a b) (j:Fin (sizeAt a b k+1)) : ℂ := channelMat a b k p j * star (channelMat a b k q j)
  change (∑u:Coupled a b,F u.1 u.2)=_ at h
  rw [Fintype.sum_sigma' (f:=F)] at h
  exact h

theorem casimir_projector (a b:ℕ) (k:Channel a b) : pairCas a b*projector a b k=casValue (sizeAt a b k) •projector a b k := by
  unfold projector
  rw [←Matrix.mul_assoc,channel_casimir,Matrix.smul_mul]

theorem measured_resolution (a b:ℕ) : pairCas a b=∑k:Channel a b,casValue (sizeAt a b k) •projector a b k := by
  calc
    _=pairCas a b*∑k:Channel a b,projector a b k := by rw [projector_sum,mul_one]
    _=∑k:Channel a b,pairCas a b*projector a b k := by rw [Finset.mul_sum]
    _=_ := by simp only [casimir_projector]

#print axioms projector_sum
#print axioms projector_trace
#print axioms measured_resolution
end
end LQG.Geometry.CGMeasuredProjectors
