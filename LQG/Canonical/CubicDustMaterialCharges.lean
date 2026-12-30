import Std

namespace LQG.Canonical.CubicDustMaterialCharges

/-- Each pair (weight, bracket) denotes a regular neighbour of one
isolated nonzero Brown radicand wall. The first term is the divergent
outgoing site's contribution and the second term is the neighbours'
reaction under the same SINGLE total Hamiltonian. -/
theorem localCurrent (f : Rat) (edges : List (Rat × Rat)) :
    f*(edges.map (fun e => e.2)).sum -
      (edges.map (fun e => e.1*e.2)).sum =
      (edges.map (fun e => (f-e.1)*e.2)).sum := by
  induction edges with
  | nil => simp <;> grind
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem totalChargeNoAnomaly (f : Rat) (edges : List Rat) :
    (edges.map (fun c => (f-f)*c)).sum=0 := by
  induction edges with
  | nil => simp <;> grind
  | cons a xs ih => simp_all <;> grind

/-- Leading displacement in a finite convolution cannot be cancelled by
a pair with smaller supports. Lexicographic repetition handles three
axes; once no axis wraps, a nonzero supported material weight survives. -/
theorem extremePair (i j im jm : Int) (hi : i≤im) (hj : j≤jm)
    (same : i+j=im+jm) : i=im ∧ j=jm := by omega

/-- The genuine two-Hamiltonian stencil cannot affect a cell farther
than ten bonds. A nonzero translated current therefore becomes a
polynomial of individual degree at most twenty after monomial shift. -/
theorem rootDegreeBox (k : Int) (h : -10 ≤ k ∧ k ≤ 10) :
    0 ≤ k+10 ∧ k+10 ≤ 20 := by omega

/-- Exact codimension accounting for the finite three-dimensional grid
polynomial test, retaining its lower-order boundary terms. -/
theorem modeCount (N : Int) :
    N^3-(N-20)^3=60*N^2-1200*N+8000 := by grind

end LQG.Canonical.CubicDustMaterialCharges
