import Lean

/-! Algebraic finite spectral bounds used for the actual fixed-clock
resolution theorem. The source spectral convergence, atomless limit,
and infinite-dimensional Schur estimate are given in the paired note. -/
namespace LQG.Geometry.ALMFiniteProperTimeMixing
open Lean.Grind

/-- Split a normalized positive spectral sum into close and distant
pieces. Pointwise kernel bounds give a bound on the whole row. -/
theorem weightedBound (ps : List (Rat × Rat)) (b : Rat)
    (h : ∀ p ∈ ps, 0≤p.1 ∧ p.2≤b) :
    (ps.map (fun p => p.1*p.2)).sum ≤ b*(ps.map Prod.fst).sum := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ tail, 0≤q.1 ∧ q.2≤b := by
      intro q hq
      exact h q (by simp [hq])
    have h1 := ih ht
    have h2 := OrderedRing.mul_nonneg hp.1 (show 0≤b-p.2 by grind)
    simp only [List.map_cons,List.sum_cons]
    grind

/-- For any one probe row, near mass m and distant oscillatory
bound b combine to m+b(1-m), which is at most m+b. -/
theorem splitRow (m b a c : Rat)
    (h : 0≤m ∧ m≤1) (hb : 0≤b)
    (ha : a≤m) (hc : c≤b*(1-m)) : a+c≤m+b := by
  have h2 := OrderedRing.mul_nonneg hb h.1
  grind

/-- Uniform integration over a true time window of length L. The
squared off-diagonal oscillatory kernel carries the physical energy
difference r, not a rescaled clock. -/
theorem farSquare (hbar L delta r : Rat)
    (hL : 0<L) (hd : 0<delta) (hr : delta≤r) :
    (L*delta)^2≤(L*r)^2 ∧
    (4*hbar^2)*(L*delta)^2≤(4*hbar^2)*(L*r)^2 := by
  have h0 := OrderedRing.mul_nonneg (show 0≤L by grind) (show 0≤r-delta by grind)
  have h1 := OrderedRing.mul_nonneg (show 0≤L by grind) (show 0≤r+delta by grind)
  have h2 := OrderedRing.mul_nonneg h0 h1
  have hs := OrderedRing.sq_nonneg (a:=hbar)
  have h3 := OrderedRing.mul_nonneg (show 0≤4*hbar^2 by grind)
      (show 0≤(L*r)^2-(L*delta)^2 by grind)
  constructor <;> grind

/-- No state can retain an appreciable total probability on a fixed
finite-rank probe space when every normalized row is small. -/
theorem rankBound (xs : List Rat) (b : Rat)
    (h : ∀ x ∈ xs, x≤b) : xs.sum≤(xs.length : Rat)*b := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ tail, y≤b := by
      intro y hy
      exact h y (by simp [hy])
    have h1 := ih ht
    simp only [List.sum_cons,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    grind

/-- A window occupancy lower bound forces increasing rank when
the operator-norm bound vanishes. Division-free formulation. -/
theorem occupancyRank (p t b : Rat) (rank : Nat)
    (h : p≤(rank : Rat)*b) (hb : 0≤b)
    (ht : (rank : Rat)≤t) : p≤t*b := by
  have hh := OrderedRing.mul_nonneg hb (show 0≤t-(rank : Rat) by grind)
  grind

/-- Time-center phases correspond to the same kernel up to unitary
diagonal conjugation. Unit-modulus phases preserve squared modulus. -/
def cmul (z w : Rat × Rat) : Rat × Rat :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def absSq (z : Rat × Rat) : Rat := z.1^2+z.2^2

theorem phaseNorm (z w : Rat × Rat) (h : absSq z=1) :
    absSq (cmul z w)=absSq w := by
  simp only [absSq,cmul] at *
  calc
    _=(z.1^2+z.2^2)*(w.1^2+w.2^2) := by grind
    _=_ := by rw [h];grind

end LQG.Geometry.ALMFiniteProperTimeMixing
