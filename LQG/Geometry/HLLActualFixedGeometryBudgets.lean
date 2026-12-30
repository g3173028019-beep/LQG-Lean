import Lean

/-! Finite budget inequalities for simultaneous fixed area, volume and
macroscopic Wilson readings. The nonzero vacuum-to-volume coefficient is
the physically computed HLLActualEmptyStarRefinementObstruction packet. -/
namespace LQG.Geometry.HLLActualFixedGeometryBudgets

/-- If each of M probes consumes probability-weight at least c in distinct
edge meters, total occupation budget b*n permits at most O(n) such probes
(after clearing arbitrary common probability denominators). -/
theorem probeBudget (n b M c occupied : Nat)
    (need : M*c ≤ occupied) (budget : occupied ≤ b*n) :
    M*c ≤ b*n :=
  Nat.le_trans need budget

/-- Mutually edge-disjoint fixed-size loops each cost linearly many occupied
edges. The extra factor n is explicit rather than inferred from volume. -/
theorem disjointMacroscopicBudget (n b M c occupied : Nat)
    (need : M*c*n ≤ occupied) (budget : occupied ≤ b*n) :
    M*c*n ≤ b*n :=
  Nat.le_trans need budget

/-- The exact commutator identity transfers the lowering norm bound into
the raising norm bound. This arithmetic applies to the disjoint local
partial-isometry class and does not presume quantum-state independence. -/
theorem raisingBudget (raising lowering count volume : Nat)
    (comm : raising ≤ lowering+count) (bound : lowering ≤ count*volume) :
    raising ≤ count*(volume+1) := by
  calc
    raising ≤ lowering+count := comm
    _ ≤ count*volume+count := Nat.add_le_add_right bound count
    _ = count*(volume+1) := by rw [Nat.mul_add, Nat.mul_one]

theorem macroscopicRootBudget (n : Nat) :
    n^3*n^3=n^6 := by rw [← Nat.pow_add]

end LQG.Geometry.HLLActualFixedGeometryBudgets
