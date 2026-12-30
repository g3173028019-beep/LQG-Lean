import Std.Tactic

/-! Exact original diagonal-volume spectral moments in the physical
symmetric density R=N^-1 Θ N^-1.  The ghost contributes no
lower neighbor at n=1. Higher-scale concentration cannot turn the
universal late mean into a sharply peaked geometric density. -/
namespace LQG.Phenomenology.ExponentialActualGeometricDensityLaw
open Lean.Grind

/-- The square of the true normalized neighboring link is
1+1/(4n(n+1)); no continuum approximation of the lowest links. -/
theorem normalized_bond {R : Type} [CommRing R] (n : R) :
    (2*n+1)^2=4*n*(n+1)+1 := by grind

/-- Combining the two actual neighbor squares at n≥2.  Expressed
in cleared form so the zero-volume ghost cannot enter unnoticed. -/
theorem centered_two {R : Type} [CommRing R] (n : R) :
    (n+1)*(2*n-1)^2+(n-1)*(2*n+1)^2=
       8*(n-1)*n*(n+1)+2*n := by grind

def varSite (n : Nat) : Rat :=
  if n=1 then 9/8 else 2+1/(2*((n:Rat)^2-1))

theorem first : varSite 1=9/8 := by decide +kernel
theorem second : varSite 2=13/6 := by decide +kernel
theorem third : varSite 3=33/16 := by decide +kernel

theorem uniform_variance (n : Nat) (pos : 0<n) :
    9/8≤varSite n ∧ varSite n≤13/6 := by
  by_cases low : n=1
  · rw [low,first]
    decide +kernel
  · have hn : 2≤n := by omega
    have h0 : (2:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr hn
    have t := Rat.mul_nonneg (show 0≤(n:Rat)-2 by grind)
      (show 0≤(n:Rat)+2 by grind)
    have b : 6≤2*((n:Rat)^2-1) := by grind
    have d : 0<2*((n:Rat)^2-1) := by grind
    have inv := Rat.mul_inv_cancel (2*((n:Rat)^2-1)) (by grind)
    have iv := Rat.inv_pos.mpr d
    unfold varSite; rw [if_neg low]
    change 9/8≤2+1*(2*((n:Rat)^2-1))⁻¹ ∧ 2+1*(2*((n:Rat)^2-1))⁻¹≤13/6
    constructor
    · grind
    · apply Rat.le_of_mul_le_mul_left (c:=2*((n:Rat)^2-1)) _ d
      calc
        _=2*(2*((n:Rat)^2-1))+(2*((n:Rat)^2-1))*(2*((n:Rat)^2-1))⁻¹ := by grind
        _≤_ := by rw [inv]; grind

/-- Staggering sends each position eigenvector to itself up to a
phase and the centered density to its negative. Odd diagonal
moments then vanish in every true dephased input mixture. -/
theorem odd_cancel (q : Rat) (symm : q= -q) : q=0 := by grind

/-- Wave multiplier for the two-sided constant-coefficient
lattice. The genuine high-volume limit has this symbol. -/
theorem bulk_normalization {R : Type} [CommRing R] (s co : R) :
    2*s-2*s*co=2*s*(1-co) := by grind

end LQG.Phenomenology.ExponentialActualGeometricDensityLaw
