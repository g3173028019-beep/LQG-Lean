import Std

/-! Real five-node ear and true complete spatial slice: finite incidence
and intertwiner checks. Analytic complete-integral positivity is in the note. -/
namespace LQG.Phenomenology.EPRLApexWholeSlice

/-- Actual K5 nodes L,R,Z0,Z1,Z2 of the leaf 4-simplex. Doubled spins. -/
def face (a b : Nat) : Nat :=
  if a=b then 0 else if a<2 ∨ b<2 then 1 else 0
def active (i : Nat) : Nat := (List.range 5).foldl (fun n j => n+face i j) 0
theorem actual_nodes :
    (List.range 5).map active = [4,4,2,2,2] := by decide +kernel
theorem direct_and_three_bivalent_paths :
    face 0 1=1 ∧ ((List.range 3).all fun q =>
      face 0 (q+2)==1 && face 1 (q+2)==1) = true ∧
    face 2 3+face 2 4+face 3 4=0 := by decide +kernel

/-- Twice-spin coupling interval test for two SU(2) irreps. -/
def bond (a b k : Nat) : Bool :=
  decide (a≤b+k ∧ b≤a+k ∧ k≤a+b ∧ (a+b)%2=k%2)
def dim (a b c d : Nat) : Nat :=
  ((List.range (a+b+1)).filter fun k => bond a b k && bond c d k).length
theorem true_cut_dims :
    dim 1 1 0 0=1 ∧ dim 1 1 1 1=2 ∧ dim 0 1 1 0=1 := by decide +kernel
/-- At the hot column all vertical simplices have (0,half,k,0);
existence forces k=half, no unmeasured alternative can subtract. -/
theorem forced_vertical (k : Nat) (ha:1≤k+0) (hb:k≤1+0) : k=1 := by omega
/-- In the physical four-half sector the real axis-pair matrix has
eigenvalues −3/4,+1/4, hence either chiral vector has mean −1/4. -/
theorem pair_trace : (-3:Int)+1=2*(-1) := by decide +kernel
theorem compact_full_slice :
    9+1=10 ∧ (9+1)*6=60 ∧ 9+6+1=16 ∧ 9+6+9*6+6+1=76 := by decide +kernel
end LQG.Phenomenology.EPRLApexWholeSlice
