import Std.Tactic

/-! Exact boundary-current contrast for two accumulation phases
of the actual future-clock Dirichlet regulator. The right-to-left
resolvent probe is made from the same auxiliary source in both
regulators. Hilbert convergence and the original right scattering
are separate analytic steps. -/
namespace LQG.Phenomenology.ExponentialDirichletCutoffDomainSelection
open Lean.Grind

/-- Real and imaginary parts of the conjugate-first channel dot
product, in the original signed temporal flux coordinates. -/
def dotR {A : Type} [CommRing A] (a b c d : A) := a*c+b*d
def dotI {A : Type} [CommRing A] (a b c d : A) := a*d-b*c

/-- Same Dirichlet accumulation phase is a neutral graph. -/
theorem neutralPhase {A : Type} [CommRing A] (x y u v : A) :
    dotR x y u v-dotR (-x) (-y) (-u) (-v)=0 ∧
    dotI x y u v-dotI (-x) (-y) (-u) (-v)=0 := by
  unfold dotR dotI; constructor <;> grind

/-- At channel one the accumulation phases 0 and π/2 are opposite.
Their true signed boundary flux is twice the norm, not zero. -/
theorem oppositePhase {A : Type} [CommRing A] (x y : A) :
    dotR x y x y-dotR x y (-x) (-y)=2*(x*x+y*y) ∧
    dotI x y x y-dotI x y (-x) (-y)=0 := by
  unfold dotR dotI; constructor <;> grind

/-- On every physical n the second accumulation phase is
(-1)^n, while the first is identically one. -/
def alt : Nat → Int
  | 0 => 1
  | n+1 => -alt n

theorem alt_sq (n : Nat) : alt n*alt n=1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [alt]; grind

theorem alt_even_step (n : Nat) : alt (n+2)=alt n := by
  simp only [alt]; grind

theorem opposite_on_first : -alt 1=1 := by decide

/-- An actual test with nonzero limiting current yields a strict
positive lower bound on a resolvent-vector discrepancy, even if
the second family has no convergent subsequence. -/
theorem separation (a d m err : Rat) (ha : 0<a) (hd : 0<d)
    (hm : 0<m) (test : 4*a*d≤m*err) :
    0<err ∧ 4*a*d/m≤err := by
  have ap : 0<a*d := Rat.mul_pos ha hd
  have inv : m*m⁻¹=1 := Rat.mul_inv_cancel m (by grind)
  have hi : 0<m⁻¹ := Rat.inv_pos.mpr hm
  constructor
  · by_cases h : 0<err
    · exact h
    · have hp := Rat.mul_nonneg (show 0≤m by grind) (show 0≤-err by grind)
      grind
  · apply Rat.le_of_mul_le_mul_left (c:=m) _ hm
    calc
      m*(4*a*d/m)=4*a*d := by
        change m*(4*a*d*m⁻¹)=4*a*d; grind
      _≤_ := by grind

/-- Fixed complex resolvent parameter cancels in the two
conjugate-first propagator tests; the uncancelled term is the
original Green-current difference. -/
theorem resolvent_green {A : Type} [CommRing A] (gw wv wc z : A) :
    (gw-z*wv)-(wc-z*wv)=gw-wc := by grind

end LQG.Phenomenology.ExponentialDirichletCutoffDomainSelection
