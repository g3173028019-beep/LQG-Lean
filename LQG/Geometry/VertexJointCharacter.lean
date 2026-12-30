import LQG.Geometry.VertexPartitionProjectors
import LQG.Geometry.HighValenceChannelRank
import LQG.SpinFoam.AllowedLevels

namespace LQG.Geometry.VertexJointCharacter
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceChannelFrame (mult)
open LQG.Geometry.HighValenceSchurChannels
open LQG.Geometry.HighValenceMeasuredSpin
open LQG.Geometry.HighValenceFusionPaths (paths labels)
open LQG.Geometry.HighValenceChannelRank (weighted_character_mean)
open LQG.Geometry.VertexAreaGeneral (Side)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexJointAreaSpectrum (joint)
open LQG.Geometry.VertexPartitionTensor (net_split tensor3_mul tensor3_trace)
open LQG.Geometry.VertexPartitionProjectors (joint_tensor)
open LQG.SpinFoam.Edge (Channel sizeAt char_cont character_fusion admissibleTriple channel_iff indexAt indexAt_size unique_size)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def multiplicity (n:ι→ℕ) (c:ℕ) : ℕ := (paths (labels n)).count c

theorem channel_trace (n:ι→ℕ) (c:ℕ) (g:SU2) : (net n g*spinProjector n c).trace=(multiplicity n c:ℂ)*character c g := by
  unfold spinProjector
  rw [mul_sum,Matrix.trace_sum]
  have h (k:mult n c) : (net n g*individual n c k).trace=character c g := by
    unfold individual
    rw [←Matrix.mul_assoc,channel_intertwines,Matrix.trace_mul_comm,←Matrix.mul_assoc,same_gram n c k k,if_pos rfl,one_smul,Matrix.one_mul]
    rfl
  simp only [h]
  simp [multiplicity,mult,nsmul_eq_mul]

theorem joint_trace (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) (g:SU2) :
    (net n g*joint n sides u d t).trace=
      ((multiplicity (sideColor n sides .up) u:ℂ)*(multiplicity (sideColor n sides .down) d:ℂ)*(multiplicity (sideColor n sides .tangent) t:ℂ))*(character u g*character d g*character t g) := by
  rw [net_split,joint_tensor,tensor3_mul,tensor3_trace,channel_trace,channel_trace,channel_trace]
  ring

instance (a b c:ℕ) : Decidable (admissibleTriple a b c) := by unfold admissibleTriple; infer_instance

theorem triple_mean (a b c:ℕ) : (∫g:SU2,character a g*character b g*character c g ∂H)=if admissibleTriple a b c then 1 else 0 := by
  simp_rw [character_fusion a b,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [weighted_character_mean]
    by_cases h:admissibleTriple a b c
    · let k:=indexAt a b c h
      have hk:sizeAt a b k=c:=indexAt_size a b c h
      rw [if_pos h,Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hne
        have hl:sizeAt a b l≠c := fun he=>hne (unique_size a b (he.trans hk.symm))
        simp [hl]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k _
      have hk:sizeAt a b k≠c := fun he=>h ((channel_iff a b c).mp ⟨k,he⟩)
      simp [hk]
  · intro k _
    exact ((char_cont (sizeAt a b k)).mul (char_cont c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

#print axioms joint_trace
#print axioms triple_mean
end
end LQG.Geometry.VertexJointCharacter
