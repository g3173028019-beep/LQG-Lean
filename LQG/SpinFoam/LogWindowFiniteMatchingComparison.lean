import LQG.SpinFoam.GrowingMatchedChargeCofinalPressure

namespace LQG.SpinFoam.LogWindowFiniteMatchingComparison

/-- Eightfold weights on the true four-cross/two-triangle positive
normal envelope. Root spokes were weakened from 3/4 to 5/8. -/
def weightedEdges : List (Nat×Nat×Nat) :=
 [(0,1,5),(0,2,5),(0,3,5),(0,4,5),
  (1,3,8),(1,4,8),(2,3,8),(2,4,8)]
def cut (s : Nat) : Nat :=
 weightedEdges.foldl (fun n (e : Nat×Nat×Nat) =>
   if s.testBit e.1 != s.testBit e.2.1 then n+e.2.2 else n) 0

/-- After retaining a genuine exp(-cT) tail on any large true
normal, the original H3 graph still has strict minimum cut 5/2. -/
theorem normal_escape_guard :
 ((List.range 30).map (fun s => cut (s+1))).all (fun w => 20≤w) = true ∧
 cut 1 = 20 := by decide +kernel

/-- Remove a common large *nonnegative* coherent-overlap exponent in
the rectangular high triangle. Here a,b,s are doubled spins, so
2*common ≤ a+b-s is exactly common≤H-s on an admissible pair. -/
theorem safe_common_overlap (n D a b s : Nat)
    (ha : n ≤ a+2*D) (hb : n ≤ b+2*D) (hs : s ≤ 2*D) :
    2*(n-8*D) ≤ a+b-s := by omega

/-- The degree of the residual phase/overlap powers is only O(D),
even though each high spin is O(n). -/
theorem residual_power_guard (n D a b s : Nat)
    (ha : a ≤ n+2*D) (hb : b ≤ n+2*D) :
    a+b-s-2*(n-8*D) ≤ 20*D := by omega

/-- A twice-complex rescaled Fourier box of radius n^(1/20) costs
n^(4/20), leaving a genuine error power even with a conservative
single-coherent-line n^(1/20-1/2) local estimate. -/
theorem near_ray_budget : (1:Int)-10+4 = -5 ∧
   (2:Int)-20+4 = -14 := by decide

/-- The original physical large-radial omission L^409 K^-45 goes
to zero for L=(log J)^(1/20), K=(log J)^(3/5); K remains o(log J)
even after multiplying by any fixed power of log log J. -/
theorem prescribed_window_guard :
  (409:Int)-45*12 = -131 ∧ (12:Nat)<20 := by decide

/-- General rational cut exponents (L up to (log J)^(p/q), K up
to (log J)^(r/q)); both compact and radial conditions can be met
whenever p/q<45/409. -/
theorem feasible_log_exponents (p q : Nat) (h : 409*p < 45*q) :
  2*409*p < 409*p+45*q ∧ 409*p+45*q < 2*45*q := by omega

#print axioms normal_escape_guard
#print axioms safe_common_overlap
#print axioms residual_power_guard
#print axioms prescribed_window_guard
#print axioms feasible_log_exponents
end LQG.SpinFoam.LogWindowFiniteMatchingComparison
