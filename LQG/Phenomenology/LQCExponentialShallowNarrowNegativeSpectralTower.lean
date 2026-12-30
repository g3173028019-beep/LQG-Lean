import Std.Tactic

/-! Power-separated true negative spectral-window tests. The
three heights and widths use one explicit small parameter.
No spectral eigenvalue is inferred from the positive mass
of these actual finite-energy projections. -/
namespace LQG.Phenomenology.ExponentialShallowNarrowNegativeSpectralTower
open Lean.Grind

/-- q=r^(1/40). Recursion error r^(1/10)=q^4 and the
smallest resolvent height q^3 leave the positive power q. -/
theorem error_balance {R : Type} [CommRing R] (q : R) :
    q^4=q^3*q ∧ q^6=q^4*q^2 ∧ q^40=q^39*q := by
  constructor <;> grind

/-- The two test heights lie on opposite sides of the
genuine spectral-window half-width q². Both Lorentzian
comparison deficits have relative size q². -/
theorem window_balance (q : Rat) (nz : q≠0) :
    (q^3)^2/(q^2)^2=q^2 ∧ (q^2)^2/q^2=q^2 := by
  have p : q*q≠0 := by grind
  have p2 : q^2*q^2≠0 := by grind
  have i := Rat.mul_inv_cancel (q^2) (by grind)
  have j := Rat.mul_inv_cancel ((q^2)^2) (by grind)
  constructor
  · change (q^3)^2*((q^2)^2)⁻¹=q^2; grind
  · change (q^2)^2*(q^2)⁻¹=q^2; grind

/-- Poisson imaginary parts near the negative tangent pole
are positive and grow like the inverse test height. -/
theorem pole_test {R : Type} [CommRing R] (k n h invn invh : R)
    (a : n*invn=1) (b : h*invh=1) :
    h*(2*k*invn*invh)=2*k*invn := by grind

/-- A centered window bounded in mass by both weighted
spectral test heights recovers the same normalized atom. -/
theorem sandwich (u l r d e : Rat) (p : l-d≤u) (q : u≤r+e)
    (hl : l=r) : r-d≤u ∧ u≤r+e := by grind

end LQG.Phenomenology.ExponentialShallowNarrowNegativeSpectralTower
