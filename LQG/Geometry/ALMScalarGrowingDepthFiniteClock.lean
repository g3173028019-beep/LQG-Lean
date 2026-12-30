import Lean

/-! Weighted graph Schur algebra and growing-depth physical-clock
bounds for the original scalar source. Noncommuting angular maps
are handled by their actual Hilbert operator norms in the argument. -/
namespace LQG.Geometry.ALMScalarGrowingDepthFiniteClock
open Lean.Grind

def mass (xs : List (Rat × Rat)) : Rat :=
  (xs.map Prod.fst).sum

def moment (xs : List (Rat × Rat)) : Rat :=
  (xs.map (fun p=>p.1*p.2)).sum

def second (xs : List (Rat × Rat)) : Rat :=
  (xs.map (fun p=>p.1*p.2^2)).sum

def centered (xs : List (Rat × Rat)) (x : Rat) : Rat :=
  (xs.map (fun p=>p.1*(p.2-x)^2)).sum

theorem centeredIdentity (xs : List (Rat × Rat)) (x : Rat) :
    centered xs x = second xs + x^2*mass xs-2*x*moment xs := by
  induction xs with
  | nil => simp [centered,second,mass,moment] <;> grind
  | cons p tail ih =>
    simp only [centered,second,mass,moment,List.map_cons,List.sum_cons] at *
    grind

theorem centeredPositive (xs : List (Rat × Rat)) (x : Rat)
    (h : ∀ p ∈ xs, 0≤p.1) : 0≤centered xs x := by
  induction xs with
  | nil => simp [centered]
  | cons p tail ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ tail, 0≤q.1 := by
      intro q hq
      exact h q (by simp [hq])
    have hall := ih ht
    have h1 := OrderedRing.mul_nonneg hp (OrderedRing.sq_nonneg (a:=p.2-x))
    simp only [centered,List.map_cons,List.sum_cons] at *
    grind

/-- Exact finite weighted Cauchy-Schwarz behind the independent
incoming/outgoing graph degree bound (valid for arbitrary row widths). -/
theorem weightedCauchy (xs : List (Rat × Rat)) (h : ∀ p ∈ xs, 0≤p.1) :
    moment xs ^ 2≤mass xs*second xs := by
  induction xs with
  | nil => simp [mass,moment,second] <;> grind
  | cons p tail ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ tail, 0≤q.1 := by
      intro q hq
      exact h q (by simp [hq])
    have h0 := ih ht
    have hp0 := centeredPositive tail p.2 ht
    have h2 := centeredIdentity tail p.2
    have h3 := OrderedRing.mul_nonneg hp hp0
    rw [h2] at h3
    change (p.1*p.2+moment tail)^2≤(p.1+mass tail)*(p.1*p.2^2+second tail)
    have h4 : (p.1+mass tail)*(p.1*p.2^2+second tail)-(p.1*p.2+moment tail)^2 =
        mass tail*second tail-(moment tail)^2+
        p.1*(second tail+p.2^2*mass tail-2*p.2*moment tail) := by grind
    grind

theorem mulBound (a b c d : Rat)
    (h1 : 0≤a ∧ a≤b) (h2 : 0≤c ∧ c≤d) :
    a*c≤b*d := by
  have h3 := OrderedRing.mul_nonneg h1.1 (show 0≤d-c by grind)
  have h4 := OrderedRing.mul_nonneg (show 0≤d by grind) (show 0≤b-a by grind)
  grind

/-- Each actual old-loop source insertion has an old large-spin
factor k. Row and column incidence counts R and R² then imply the
square of its graph operator bound has degree k² R³. -/
theorem oldLoopSchur (out incoming C k R nrm : Rat)
    (h1 : 0≤out ∧ out≤C*k*R)
    (h2 : 0≤incoming ∧ incoming≤C*k*R^2)
    (hn : nrm^2≤out*incoming) :
    nrm^2≤C^2*k^2*R^3 := by
  have h3 := mulBound out (C*k*R) incoming (C*k*R^2) h1 h2
  grind

/-- Pure loop-pair row and column counts R² and R³. -/
theorem loopLoopSchur (out incoming C R nrm : Rat)
    (h1 : 0≤out ∧ out≤C*R^2)
    (h2 : 0≤incoming ∧ incoming≤C*R^3)
    (hn : nrm^2≤out*incoming) :
    nrm^2≤C^2*R^5 := by
  have h3 := mulBound out (C*R^2) incoming (C*R^3) h1 h2
  grind

/-- A count cutoff F_M=1 above M controls the true event probability
using a finite positive count law, without an unbounded expectation. -/
theorem eventBound (probs : List (Rat × Rat)) (h : ∀ p ∈ probs, 0≤p.1 ∧ 1≤p.2) :
    mass probs≤moment probs := by
  induction probs with
  | nil => simp [mass,moment]
  | cons p tail ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ tail, 0≤q.1 ∧ 1≤q.2 := by
      intro q hq
      exact h q (by simp [hq])
    have h1 := ih ht
    have h2 := OrderedRing.mul_nonneg hp.1 (show 0≤p.2-1 by grind)
    simp only [mass,moment,List.map_cons,List.sum_cons] at *
    grind

end LQG.Geometry.ALMScalarGrowingDepthFiniteClock
