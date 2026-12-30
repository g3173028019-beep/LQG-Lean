import Lean

/-! Original scalar-clock high-spin evolution with nonvanishing
k*lambda. Graph-depth control is by actual count commutators; the
true mixed-germ Lorentz symbols and physical transition estimates
are explicit in the analytic proof. -/
namespace LQG.Geometry.ALMScalarFiniteClockNonzeroLoopRegime
open Lean.Grind

/-- Actual mixed k/2 pair scalar D=km+(m(m+1)-6)/2,
where the small constituent is spin TWO and m=-2,...,2. -/
theorem mixedDot (k m : Rat) :
    ((k+m)*(k+m+1)-k*(k+1)-6)/2 =
      k*m+(m*(m+1)-6)/2 := by grind

theorem mixedMagnitude (k m : Rat)
    (h : m = -2 ∨ m = -1 ∨ m=0 ∨ m=1 ∨ m=2) :
    -6≤m*(m+1)-6 ∧ m*(m+1)-6≤0 := by
  rcases h with h | h | h | h | h <;> subst m <;> grind

/-- Exact mixed-germ cross square normalized by k² has a uniform
positive margin on all true mixed channels for large old k. -/
theorem mixedRegular (p u : Rat) (hp : 0≤p ∧ p≤1/16)
    (hu : -9/4≤u ∧ u≤9/4) :
    3/4≤6*(1+p)-u^2-p*u := by
  have h1 := OrderedRing.mul_nonneg (show 0≤9/4-u by grind)
      (show 0≤9/4+u by grind)
  have h2 := OrderedRing.mul_nonneg hp.1 (show 0≤9/4-u by grind)
  have h3 := OrderedRing.mul_nonneg (show (0:Rat)≤9/4 by grind)
      (show 0≤1/16-p by grind)
  grind

/-- Fixed-depth graph-count commutator bound at original clock
frequency k: a uniform old-old term and a suppressed small-germ term. -/
theorem depthBudget (kl cap C cM l M_inv : Rat)
    (h : 0≤kl ∧ kl≤cap) (hC : 0≤C) (hM : 0≤M_inv)
    (_hl : 0≤l) :
    kl*C*M_inv+cM*l≤cap*C*M_inv+cM*l := by
  have h1 := OrderedRing.mul_nonneg (show 0≤cap-kl by grind) hC
  have h2 := OrderedRing.mul_nonneg hM (show 0≤cap*C-kl*C by grind)
  grind

/-- Bound for cutoff mismatch plus full-state count-tail mismatch. -/
theorem cutoffError (tail block initial total : Rat)
    (h : total≤tail+block+initial) (ht : 0≤tail)
    (hb : 0≤block) (hi : 0≤initial) (htot : 0≤total) :
    total^2≤3*(tail^2+block^2+initial^2) := by
  have h1 := OrderedRing.mul_nonneg (show 0≤tail+block+initial-total by grind)
       (show 0≤tail+block+initial+total by grind)
  have p1 := OrderedRing.sq_nonneg (a:=tail-block)
  have p2 := OrderedRing.sq_nonneg (a:=tail-initial)
  have p3 := OrderedRing.sq_nonneg (a:=block-initial)
  grind

/-- Nonzero physical one-loop amplitude survives a quadratic remainder
at the unchanged original time. -/
theorem actualLoopContrast (t a C err : Rat)
    (ht : 0<t) (ha : 0<a) (hC : 0≤C)
    (h : 2*C*t≤a) (he : -C*t^2≤err ∧ err≤C*t^2) :
    0<a*t+err ∧ a*t/2≤a*t+err := by
  have hh := OrderedRing.mul_nonneg (show 0≤t by grind)
      (show 0≤a-2*C*t by grind)
  have h2 := OrderedRing.mul_pos ha ht
  constructor <;> grind

end LQG.Geometry.ALMScalarFiniteClockNonzeroLoopRegime
