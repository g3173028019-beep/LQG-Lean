import Lean

/-! Finite collective energy code comparison at the identical original
clock, without an assumption of interval overlap at finite color. -/
namespace LQG.Geometry.ALMAbsoluteClockCollectiveRefinement
open Lean.Grind

/-- With N sites, a fixed number of selected true high bands produces
the baseline plus its excitation count times the actual band gap. -/
theorem countCenter (N n lo hi : Rat) :
    (N-n)*lo+n*hi=N*lo+n*(hi-lo) := by grind

theorem compareCenters (C F p q n dc df : Rat) :
    (F+q*n*df)-(C+p*n*dc)-(F-C)=n*(q*df-p*dc) := by grind

/-- A common phase offset corrects only the baseline, not a frequency
change. The actual unmatched excitation increment controls all code
levels uniformly. -/
theorem compareError (C F p q n d dc df e : Rat)
    (hn : 0≤n ∧ n≤d) (he : 0≤e)
    (h : -e≤q*df-p*dc ∧ q*df-p*dc≤e) :
    -d*e≤(F+q*n*df)-(C+p*n*dc)-(F-C) ∧
     (F+q*n*df)-(C+p*n*dc)-(F-C)≤d*e := by
  have h1 := OrderedRing.mul_nonneg hn.1 (show 0≤q*df-p*dc+e by grind)
  have h2 := OrderedRing.mul_nonneg hn.1 (show 0≤e-(q*df-p*dc) by grind)
  have h3 := OrderedRing.mul_nonneg he (show 0≤d-n by grind)
  constructor <;> grind

/-- Actual physical frequency deviations of all independent sites
add at fixed clock; no claim of independent errors after selection. -/
theorem sumWindow (xs : List Rat) (eta : Rat)
    (h : ∀ x ∈ xs, -eta≤x ∧ x≤eta) :
    -(xs.length : Rat)*eta≤xs.sum ∧ xs.sum≤(xs.length : Rat)*eta := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, -eta≤y ∧ y≤eta := by
      intro y hy
      exact h y (by simp [hy])
    have h2 := ih ht
    simp only [List.sum_cons,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    constructor <;> grind

theorem clockTolerance (T nc nf dc df n eta e : Rat)
    (hT : 0≤T) (_he : 0≤eta) (_he2 : 0≤e)
    (h : -e≤df-dc ∧ df-dc≤e)
    (hn : 0≤n)
    (d1 d2 : Rat) (hc : -nc*eta≤d1 ∧ d1≤nc*eta)
    (hf : -nf*eta≤d2 ∧ d2≤nf*eta) :
    -T*((nc+nf)*eta+n*e) ≤ T*(d2-d1+n*(df-dc)) ∧
      T*(d2-d1+n*(df-dc)) ≤ T*((nc+nf)*eta+n*e) := by
  have h1 := OrderedRing.mul_nonneg hn (show 0≤df-dc+e by grind)
  have h2 := OrderedRing.mul_nonneg hn (show 0≤e-(df-dc) by grind)
  have h3 := OrderedRing.mul_nonneg hT
    (show 0≤d2-d1+n*(df-dc)+(nc+nf)*eta+n*e by grind)
  have h4 := OrderedRing.mul_nonneg hT
    (show 0≤(nc+nf)*eta+n*e-(d2-d1+n*(df-dc)) by grind)
  constructor <;> grind

/-- Different increasing prefix counts give disjoint actual low/high
spectral rectangles. They may be identified by energy histograms in
a symmetric realization, without assigning vertex addresses. -/
theorem prefixSeparated (p n m N : Nat) (hp : 0<p)
    (hn : n<m) (hN : p*m≤N) :
    p*n<N ∧ ¬ p*n<p*n ∧ p*n<p*m := by
  have ht := Nat.mul_lt_mul_of_pos_left hn hp
  omega

/-- Both coarse and fine code counts fit a single ordinary 8-way
physical subdivision if enough coarse sites are chosen. -/
theorem capacity (p q d : Nat) :
    p*d≤(p+q)*d ∧ q*d≤8*((p+q)*d) := by
  have hp := Nat.mul_le_mul_right d (show p≤p+q by omega)
  have hq := Nat.mul_le_mul_right d (show q≤p+q by omega)
  constructor
  · exact hp
  · omega

end LQG.Geometry.ALMAbsoluteClockCollectiveRefinement
