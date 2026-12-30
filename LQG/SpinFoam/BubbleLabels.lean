import LQG.SpinFoam.EdgeChannelInterval

/-! Why the preceding one-internal-face cutoff cannot be generalized by
counting: with THREE (or FOUR) common tetrahedra there are infinitely many
genuinely allowed internal labels at fixed zero exterior spins. This is an
exact kinematic witness, not a lower bound on a dynamical bubble integral. -/
namespace LQG.SpinFoam.Edge
open Finset
open scoped BigOperators
noncomputable section

def between (a b:Tet) (h:a≠b) : Face :=
  if hab:a<b then ⟨(a,b),hab⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩
def faceAt (a:Tet) (i:Fin 4) := between a (a.succAbove i) (a.ne_succAbove i)
def labelsAt (L:Face→ℕ) (a:Tet) : Spins :=fun i=>L (faceAt a i)
def labelRank (L:Face→ℕ) (a:Tet) := Module.finrank ℂ (intertwinerSpace (labelsAt L a))

/-- Closed internal strands in the completely labeled three-tetrahedron
gluing. All six remaining boundary-to-bulk links and the final boundary
link are fixed at zero; unequal labels are not kinematically diagonal. -/
def threeLabels (x y z : ℕ) (e:Face) :=
  if e.val=(0,1) then x else if e.val=(0,2) then y else if e.val=(1,2) then z else 0

theorem three_node_values (x y z:ℕ) :
    labelsAt (threeLabels x y z) 0=![x,y,0,0] ∧ labelsAt (threeLabels x y z) 1=![x,z,0,0] ∧
    labelsAt (threeLabels x y z) 2=![y,z,0,0] ∧ labelsAt (threeLabels x y z) 3=![0,0,0,0] ∧
    labelsAt (threeLabels x y z) 4=![0,0,0,0] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>rfl

theorem rank_two (a b:ℕ) : closedRank a b 0 0=if a=b then 1 else 0 := by
  unfold closedRank low high;split <;>split <;>omega

theorem rank_vac : closedRank 0 0 0 0=1 := by decide

theorem triple_nonzero_iff (x y z:ℕ) : (∀ a:Tet,0<labelRank (threeLabels x y z) a) ↔ x=y ∧ y=z := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := three_node_values x y z
  have A (i:Tet) : labelRank (threeLabels x y z) i =
      closedRank (labelsAt (threeLabels x y z) i 0) (labelsAt (threeLabels x y z) i 1)
        (labelsAt (threeLabels x y z) i 2) (labelsAt (threeLabels x y z) i 3):=true_edge_rank _
  constructor
  · intro h;have ha:=h 0;have hb:=h 2
    simp only [A,h0,h2] at ha hb
    change 0<closedRank x y 0 0 at ha;change 0<closedRank y z 0 0 at hb
    rw [rank_two] at ha hb
    exact ⟨by by_contra hn;rw [if_neg hn] at ha;omega,by by_contra hn;rw [if_neg hn] at hb;omega⟩
  · rintro ⟨rfl,rfl⟩ a
    rw [A];fin_cases a
    · change 0<closedRank x x 0 0;rw [rank_two];simp
    · change 0<closedRank x x 0 0;rw [rank_two];simp
    · change 0<closedRank x x 0 0;rw [rank_two];simp
    · change 0<closedRank 0 0 0 0;decide
    · change 0<closedRank 0 0 0 0;decide

/-- For four shared tetrahedra, six internal faces have the same doubled
spin 2r, and the four exterior legs are zero. At the four internal nodes
the spin channel is (2r,2r,2r,0): it contains exactly one singlet. -/
def fourLabels (r:ℕ) (e:Face) : ℕ:=if e.val.2<4 then 2*r else 0

theorem four_node_values (r:ℕ) (a:Tet) : labelsAt (fourLabels r) a=
    if a=4 then ![0,0,0,0] else ![2*r,2*r,2*r,0] := by
  funext i;fin_cases a <;>fin_cases i <;>rfl

theorem four_all_rank_one (r:ℕ) (a:Tet) : labelRank (fourLabels r) a=1 := by
  rw [labelRank,true_edge_rank,four_node_values];split
  · rfl
  · change closedRank (2*r) (2*r) (2*r) 0=1
    unfold closedRank low high;split <;>omega

theorem no_common_cutoff (K:ℕ) : ∃ L:Face→ℕ, (∀ a:Tet,labelRank L a=1) ∧
    (∀ e:Face,e.val.2=4→L e=0) ∧ ∀ e:Face,e.val.2<4→K<L e := by
  refine ⟨fourLabels (K+1),four_all_rank_one _,?_,?_⟩
  · intro e h;simp [fourLabels,h]
  · intro e h;simp [fourLabels,h];omega

#print axioms triple_nonzero_iff
#print axioms no_common_cutoff
end
end LQG.SpinFoam.Edge
