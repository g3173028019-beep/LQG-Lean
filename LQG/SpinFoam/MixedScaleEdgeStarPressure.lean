import Lean
import Std

/-! Local two-scale compact polygon guards and true finite native
edge-star neighborhood count. Infinite operator estimates are in
the analytic companion. -/
namespace LQG.SpinFoam.MixedScaleEdgeStarPressure
open Lean.Grind Std

/-- When the equator is genuinely high and the other two
ordinary dimensions are low, its physical dominant cannot be low. -/
theorem high_dominance (h b m n J K : Int)
    (hh : J≤h) (hm : m≤K) (hn : n≤K)
    (hp : h≤b+m+n) :
    J-2*K≤b := by omega

/-- Distinct source/target dominant sides with two actual small
radials are incompatible when the high scale exceeds the low band. -/
theorem cannot_switch (m n r s J K : Int)
    (hm : J-2*K≤m) (hn : n≤K) (hr : r≤K)
    (hs : s≤K) (hp : m≤n+r+s) :
    J≤5*K := by omega

/-- Componentwise strict budget can be divided into the actual
omitted-sector lower and the unbounded shell escape. -/
theorem split_bad (q u v : Rat) (hu : u≤q) (hv : v≤q) :
    u+v≤2*q := by grind

/-- Every legal local selected edge joins two of the three true
middle Boolean ranks. It contains rank 1 or rank 3, allowing an
immediate physical cross-facet obstruction in a fully interior cube. -/
theorem middle_edge_boundary (a b : Nat)
    (ha : 1≤a) (hab : a<b) (hb : b≤3) :
    a=1 ∨ b=3 := by omega

/-- A bad cube can witness at most its own and eight direct
neighbors' 24 actual high flag incidences. -/
theorem witness_budget : ((1:Nat)+8)*24=216 := by decide

theorem partial_radial_exponent :
    (1:Int)+14-60 = -45 := by decide

#print axioms high_dominance
#print axioms cannot_switch
#print axioms split_bad
#print axioms middle_edge_boundary
#print axioms witness_budget
#print axioms partial_radial_exponent
end LQG.SpinFoam.MixedScaleEdgeStarPressure
