import LQG.SpinFoam.TetraChannelRank

/-! A necessary and sufficient selection rule *for existence of a nonzero
intertwiner*. It does not say that a vertex for every admissible exterior
boundary is nonzero. All spin labels below are doubled integers. -/
namespace LQG.SpinFoam.Edge
open Finset
open scoped BigOperators
noncomputable section

def admissibleTriple (a b r : ℕ) : Prop :=
  a≤b+r ∧ b≤a+r ∧ r≤a+b ∧ (a+b-r)%2=0

theorem channel_iff (a b r : ℕ) :
    (∃ k:Channel a b,sizeAt a b k=r) ↔ admissibleTriple a b r := by
  constructor
  · rintro ⟨⟨k,hk⟩,rfl⟩;unfold admissibleTriple sizeAt;dsimp;omega
  · rintro ⟨ha,hb,hr,hp⟩
    refine ⟨⟨(a+b-r)/2,by omega⟩,?_⟩
    unfold sizeAt;dsimp;omega

theorem multiplicity_pos (a b c d : ℕ) :
    0 < multiplicity a b c d ↔ ∃ r,admissibleTriple a b r ∧ admissibleTriple c d r := by
  unfold multiplicity
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _=>Nat.zero_le _),Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,l,h⟩
    have hk : sizeAt a b k=sizeAt c d l := by split at h <;> omega
    exact ⟨_,(channel_iff _ _ _).1 ⟨k,rfl⟩,(channel_iff _ _ _).1 ⟨l,hk.symm⟩⟩
  · rintro ⟨r,h1,h2⟩
    obtain ⟨k,hk⟩ := (channel_iff _ _ _).2 h1
    obtain ⟨l,hl⟩ := (channel_iff _ _ _).2 h2
    exact ⟨k,l,by rw [hk,hl];simp⟩

def fourAdmissible (a b c d:ℕ) : Prop :=
  (a+b+c+d)%2=0 ∧ a≤b+c+d ∧ b≤a+c+d ∧ c≤a+b+d ∧ d≤a+b+c

theorem physical_admissibility (a b c d : ℕ) :
    0 < multiplicity a b c d ↔ fourAdmissible a b c d := by
  rw [multiplicity_pos]
  unfold fourAdmissible admissibleTriple
  constructor
  · rintro ⟨r,h1,h2⟩;omega
  · intro h
    exact ⟨min (a+b) (c+d),by omega⟩

theorem nonzero_intertwiner_iff (s : Spins) :
    0<Module.finrank ℂ (intertwinerSpace s) ↔ fourAdmissible (s 0) (s 1) (s 2) (s 3) := by
  rw [tetrahedral_channel_rank,physical_admissibility]

#print axioms nonzero_intertwiner_iff
end
end LQG.SpinFoam.Edge
