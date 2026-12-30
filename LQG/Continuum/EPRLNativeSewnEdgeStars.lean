import LQG.Continuum.EPRLNativeSewnIncidence
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
theorem actual_edge_star_tree : ∀ i:RodInc,
    rodMask (root i)=rodMask i ∧ depth (root i)=0 ∧
    (if i=root i then True else
      depth (parent i)<depth i ∧ root (parent i)=root i ∧
      sharedRod i (parent i) (witnessA i) (witnessB i)) := by decide +kernel

theorem edge_star_max_depth : ∀ i:RodInc,depth i≤6 := by decide +kernel

/-- An actual local edge array normalized to the common physical
basepoint glues into one global array on the fifteen true rod types
as soon as it agrees on the actual shared-tetrahedron readouts. -/
theorem actual_sewn_rod_array (x:RodInc→ℂ)
    (seam:∀ i j t u,sharedRod i j t u→x i=x j) :
    ∃ y:RodType→ℂ,∀ i:RodInc,x i=y (Fin.ofNat 15 (rodMask i-1)) := by
  have hh : ∀ n:Nat,∀ i:RodInc,depth i=n→x i=x (root i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hn
      by_cases he:i=root i
      · exact congrArg x he
      · have hp := (actual_edge_star_tree i).2.2
        rw [if_neg he] at hp
        have hlt:depth (parent i)<n := by omega
        calc
          x i=x (parent i):=seam i (parent i) (witnessA i) (witnessB i) hp.2.2
          _=x (root (parent i)):=ih _ hlt _ rfl
          _=x (root i):=congrArg x hp.2.1
  refine ⟨fun m=>x (Fin.ofNat 240 roots[m.val]!),?_⟩
  intro i
  have hi := native_rod_masks i
  have hlt:rodMask i-1<15 := by omega
  simpa [root,Fin.val_ofNat, Nat.mod_eq_of_lt hlt] using hh (depth i) i rfl

#print axioms actual_edge_star_tree
#print axioms actual_sewn_rod_array
end
end LQG.Continuum.EPRLNativeSewnIncidence
