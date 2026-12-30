import LQG.Geometry.VertexPartitionTensor
import LQG.Geometry.VertexJointAreaSpectrum

namespace LQG.Geometry.VertexPartitionProjectors
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.LegSubsetLift (other)
open LQG.Geometry.VertexAreaGeneral (Side)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexPartitionTensor
open LQG.Geometry.HighValenceMeasuredSpin (spinProjector)
open LQG.Geometry.VertexJointAreaSpectrum (joint)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem other_eq (n:ι→ℕ) (sides:ι→Side) (s:Side) (p q:SpinBasis n) :
    other n (sideSet sides s) p=other n (sideSet sides s) q ↔ ∀ t:Side,t≠s→part n sides t p=part n sides t q := by
  constructor
  · intro h t ht
    funext i
    have hi : sides i.val=t := by simpa [sideSet] using i.property
    have hj : i.val∉sideSet sides s := by simp [sideSet,hi,ht]
    exact congrFun h ⟨i.val,hj⟩
  · intro h
    funext i
    have hi : sides i.val≠s := by simpa [sideSet] using i.property
    exact congrFun (h (sides i.val) hi) ⟨i.val,by simp [sideSet]⟩

theorem other_up (n:ι→ℕ) (sides:ι→Side) (p q:SpinBasis n) :
    other n (sideSet sides .up) p=other n (sideSet sides .up) q ↔ part n sides .down p=part n sides .down q ∧ part n sides .tangent p=part n sides .tangent q := by
  rw [other_eq]
  constructor
  · intro h;exact ⟨h .down (by decide),h .tangent (by decide)⟩
  · rintro ⟨hd,ht⟩ s hs;cases s
    · exact (hs rfl).elim
    · exact hd
    · exact ht

theorem other_down (n:ι→ℕ) (sides:ι→Side) (p q:SpinBasis n) :
    other n (sideSet sides .down) p=other n (sideSet sides .down) q ↔ part n sides .up p=part n sides .up q ∧ part n sides .tangent p=part n sides .tangent q := by
  rw [other_eq]
  constructor
  · intro h;exact ⟨h .up (by decide),h .tangent (by decide)⟩
  · rintro ⟨hu,ht⟩ s hs;cases s
    · exact hu
    · exact (hs rfl).elim
    · exact ht

theorem other_tangent (n:ι→ℕ) (sides:ι→Side) (p q:SpinBasis n) :
    other n (sideSet sides .tangent) p=other n (sideSet sides .tangent) q ↔ part n sides .up p=part n sides .up q ∧ part n sides .down p=part n sides .down q := by
  rw [other_eq]
  constructor
  · intro h;exact ⟨h .up (by decide),h .down (by decide)⟩
  · rintro ⟨hu,hd⟩ s hs;cases s
    · exact hu
    · exact hd
    · exact (hs rfl).elim

theorem up_tensor (n:ι→ℕ) (sides:ι→Side) (c:ℕ) :
    sideProjector n sides .up c=tensor3 n sides (spinProjector (sideColor n sides .up) c) 1 1 := by
  ext p q
  unfold sideProjector
  rw [LQG.Geometry.LegSubsetLift.lift_entry,tensor3_entry]
  simp only [Matrix.one_apply,other_up]
  by_cases hd:part n sides .down p=part n sides .down q <;> by_cases ht:part n sides .tangent p=part n sides .tangent q <;> simp [hd,ht] <;> rfl

theorem down_tensor (n:ι→ℕ) (sides:ι→Side) (c:ℕ) :
    sideProjector n sides .down c=tensor3 n sides 1 (spinProjector (sideColor n sides .down) c) 1 := by
  ext p q
  unfold sideProjector
  rw [LQG.Geometry.LegSubsetLift.lift_entry,tensor3_entry]
  simp only [Matrix.one_apply,other_down]
  by_cases hu:part n sides .up p=part n sides .up q <;> by_cases ht:part n sides .tangent p=part n sides .tangent q <;> simp [hu,ht] <;> rfl

theorem tangent_tensor (n:ι→ℕ) (sides:ι→Side) (c:ℕ) :
    sideProjector n sides .tangent c=tensor3 n sides 1 1 (spinProjector (sideColor n sides .tangent) c) := by
  ext p q
  unfold sideProjector
  rw [LQG.Geometry.LegSubsetLift.lift_entry,tensor3_entry]
  simp only [Matrix.one_apply,other_tangent]
  by_cases hu:part n sides .up p=part n sides .up q <;> by_cases hd:part n sides .down p=part n sides .down q <;> simp [hu,hd] <;> rfl

theorem joint_tensor (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) :
    joint n sides u d t=tensor3 n sides (spinProjector (sideColor n sides .up) u) (spinProjector (sideColor n sides .down) d) (spinProjector (sideColor n sides .tangent) t) := by
  unfold joint
  rw [up_tensor,down_tensor,tangent_tensor,tensor3_mul,tensor3_mul]
  simp

#print axioms joint_tensor
end
end LQG.Geometry.VertexPartitionProjectors
