import LQG.Geometry.HighValenceChannelRank

namespace LQG.Geometry.HighValenceMixedRank
noncomputable section
open Matrix
open LQG.Kinematics.Graph
open LQG.Geometry.ActualAL LQG.Geometry.OrientedVertex
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceHaarRank LQG.Geometry.HighValenceFusionPaths
open LQG.Geometry.HighValenceChannelRank
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def inputFlag : Option ι→Bool := fun o=>o.isNone

def mixedSpace (n:ι→ℕ) (c:ℕ) : Submodule ℂ (SpinBasis (extend n c)→ℂ) where
  carrier := {v | ∀g:SU2,orientNet (extend n c) inputFlag g*ᵥv=v}
  zero_mem' g := Matrix.mulVec_zero _
  add_mem' hu hv g := by rw [Matrix.mulVec_add,hu g,hv g]
  smul_mem' z v hv g := by rw [Matrix.mulVec_smul,hv g]

def bridgeEquiv (n:ι→ℕ) (c:ℕ) : mixedSpace n c ≃ₗ[ℂ] fixedSpace (extend n c) where
  toFun v := ⟨bridge (extend n c) inputFlag*ᵥv.val,(fixed_iff (extend n c) inputFlag v.val).mp v.property⟩
  invFun w := ⟨(bridge (extend n c) inputFlag)ᴴ*ᵥw.val,by
    apply (fixed_iff (extend n c) inputFlag _).mpr
    intro g
    have h : bridge (extend n c) inputFlag*ᵥ((bridge (extend n c) inputFlag)ᴴ*ᵥw.val) = w.val := by
      rw [mulVec_mulVec,bridge_right,one_mulVec]
    rw [h]
    exact w.property g⟩
  left_inv v := by apply Subtype.ext;change (bridge (extend n c) inputFlag)ᴴ*ᵥ(bridge (extend n c) inputFlag*ᵥv.val)=v.val;rw [mulVec_mulVec,bridge_left,one_mulVec]
  right_inv v := by apply Subtype.ext;change bridge (extend n c) inputFlag*ᵥ((bridge (extend n c) inputFlag)ᴴ*ᵥv.val)=v.val;rw [mulVec_mulVec,bridge_right,one_mulVec]
  map_add' u v := by apply Subtype.ext;change bridge (extend n c) inputFlag*ᵥ(u.val+v.val)=bridge (extend n c) inputFlag*ᵥu.val+bridge (extend n c) inputFlag*ᵥv.val;rw [mulVec_add]
  map_smul' z v := by apply Subtype.ext;change bridge (extend n c) inputFlag*ᵥ(z •v.val)=z • (bridge (extend n c) inputFlag*ᵥv.val);rw [mulVec_smul]

theorem mixed_rank (n:ι→ℕ) (c:ℕ) : Module.finrank ℂ (mixedSpace n c)=(paths (labels n)).count c := by rw [(bridgeEquiv n c).finrank_eq,channel_rank]

#print axioms bridgeEquiv
#print axioms mixed_rank
end
end LQG.Geometry.HighValenceMixedRank
