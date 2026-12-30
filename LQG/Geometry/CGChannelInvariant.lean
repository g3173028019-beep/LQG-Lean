import LQG.SpinFoam.AllowedLevels
import LQG.Geometry.OrientedVertex

namespace LQG.Geometry.CGChannelInvariant
noncomputable section
open Matrix Finset
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.ActualAL
open LQG.Geometry.OrientedVertex

def colors (a b c:ℕ) : Spins := ![a,b,c,0]
def incoming : Fin 4→Bool := fun i=>decide (i=2)

theorem zero_channel_size (c:ℕ) (k:Channel c 0) : sizeAt c 0 k=c := by
  have hk : (k:ℕ)=0 := by have h:=k.isLt;change (k:ℕ) < min c 0+1 at h;omega
  simp [sizeAt,hk]

theorem matching_multiplicity (a b:ℕ) (k:Channel a b) : LQG.SpinFoam.Edge.multiplicity a b (sizeAt a b k) 0=1 := by
  unfold LQG.SpinFoam.Edge.multiplicity
  have h (p:Channel a b) : sizeAt a b p=sizeAt a b k ↔ p=k := ⟨fun h=>unique_size a b h,fun h=>congrArg (sizeAt a b) h⟩
  simp_rw [zero_channel_size,h]
  simp [Channel]

theorem actual_rank_one (a b:ℕ) (k:Channel a b) :
    Module.finrank ℂ (intertwinerSpace (colors a b (sizeAt a b k)))=1 := by
  rw [tetrahedral_channel_rank]
  exact matching_multiplicity a b k

theorem outgoing_nonzero (a b:ℕ) (k:Channel a b) : ∃v:SpinBasis (colors a b (sizeAt a b k))→ℂ,
    v≠0 ∧ ∀g:SU2,action (colors a b (sizeAt a b k)) g*ᵥv=v := by
  let s:=colors a b (sizeAt a b k)
  have h:0<Module.finrank ℂ (intertwinerSpace s) := by rw [actual_rank_one];norm_num
  obtain ⟨v,hv⟩:=Module.finrank_pos_iff_exists_ne_zero.mp h
  refine ⟨v.val,?_,v.property⟩
  intro h0
  apply hv
  exact Subtype.ext h0

theorem incoming_nonzero (a b:ℕ) (k:Channel a b) : ∃v:SpinBasis (colors a b (sizeAt a b k))→ℂ,
    v≠0 ∧ ∀g:SU2,orientNet (colors a b (sizeAt a b k)) incoming g*ᵥv=v := by
  let s:=colors a b (sizeAt a b k)
  obtain ⟨u,hu,hg⟩:=outgoing_nonzero a b k
  let v:SpinBasis s→ℂ := (bridge s incoming)ᴴ*ᵥu
  have hv:bridge s incoming*ᵥv=u := by unfold v;rw [mulVec_mulVec,bridge_right,one_mulVec]
  have hne:v≠0 := by intro h;rw [h,mulVec_zero] at hv;exact hu hv.symm
  refine ⟨v,hne,?_⟩
  apply (fixed_iff s incoming v).mpr
  intro g
  rw [hv]
  exact hg g

#print axioms matching_multiplicity
#print axioms actual_rank_one
#print axioms incoming_nonzero
end
end LQG.Geometry.CGChannelInvariant
