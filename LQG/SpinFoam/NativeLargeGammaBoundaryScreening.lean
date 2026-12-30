import Lean
import Std

/-! Cleared finite ratio recursion arithmetic for true exterior
boundary screening, with the complex analytic and physical
operator argument in the accompanying note. -/
namespace LQG.SpinFoam.NativeLargeGammaBoundaryScreening
open Lean.Grind Std

/-- Inductive influence budget: direct perturbation contributes
at most 2u units after exponential distance factor, while the
smaller-set ratio dependence costs at most half the budget. -/
theorem influence_budget (u a b : Rat)
    (ha : a≤2*u) (hb : b≤2*u) : a+b≤4*u := by grind

/-- A connected physical polymer involving both separated
marked cubes has at least distance+one vertices. -/
theorem path_size (k d : Nat) (h : d+1≤k) : d≤k-1 := by omega

/-- A one-face adjacency path from a marked cube to any
neighbor of a connected k-polymer rooted elsewhere can reduce
distance by at most k. -/
theorem neighborhood_distance (d v k : Int)
    (h : d≤v+k) : d-k≤v := by omega

#print axioms influence_budget
#print axioms path_size
#print axioms neighborhood_distance
end LQG.SpinFoam.NativeLargeGammaBoundaryScreening
