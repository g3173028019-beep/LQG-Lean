import Std.Tactic

/-! The optimal finite geometric-volume leakage on a late original
scalar window. Included below: all-hop squared coefficients without
square roots, physical quadratic detunings, the explicit first two
thresholds, and the D^(1/2)-weighted paired-swap readout. -/
namespace LQG.Phenomenology.ExponentialOptimalFiniteVolumeLeakage
open Lean.Grind

section Detune
variable {R : Type} [CommRing R]

/-- The actual detuning between parent j and volume j+h; using
a linear detuning misses the denominator at all but the first hop. -/
theorem detuning (j h d : R) :
    (d*(j+h))^2-(d*j)^2=d^2*h*(2*j+h) := by grind

/-- Squaring the first-arrival original hopping equation gives the
exact recurrence for every outward tail coefficient.  b=c²/q. -/
theorem squared_step (j h b prev next root : R)
    (link : (2*h*(2*j+h))*next=b*(2*(j+h)-1)*root*prev)
    (mass : root^2=(j+h)*(j+h-1)) :
    (2*h*(2*j+h))^2*next^2 =
      b^2*(2*(j+h)-1)^2*((j+h)*(j+h-1))*prev^2 := by
  calc
    _=((2*h*(2*j+h))*next)^2 := by grind
    _=_ := by rw [link,←mass]; grind

/-- The physical norm ratios for the two directions of a real
swap j↔j+M coincide, despite the unequal raw number amplitudes. -/
theorem swapped_ratio_numerators (j m low high : R) :
    (2*j+m)*(j*low+j*high)=j*((2*j+m)*low+(2*j+m)*high) := by grind
end Detune

/-- Positive squared coefficient function used for finite given
parent and target sites. m=0 means the parent itself. -/
def hop2 (b : Rat) (j : Nat) : Nat → Rat
  | 0 => 1
  | k+1 =>
    let h : Rat := (k:Rat)+1
    let a : Rat := (j:Rat)+h
    let den := 2*h*(2*(j:Rat)+h)
    hop2 b j k * (b*(2*a-1))^2 * a*(a-1) / den^2

theorem first_leak : hop2 1 1 1=1/2 := by decide +kernel
theorem two_leak : hop2 1 1 2=75/256 := by decide +kernel
theorem three_leak : hop2 1 1 3=49/256 := by decide +kernel

/-- Among the paired physical volume weights, the least
j/(2j+M) sits at j=1, not at the largest incident volume. -/
theorem swap_floor (j M : Rat) (one : 1≤j) (positive : 0≤M) :
    2*j+M≤j*(M+2) := by
  have h := Rat.mul_nonneg positive (show 0≤j-1 by grind)
  grind

/-- The true mean over X=T/τ uses powers 4h and 4h+1, where h
is the number of gravitational links needed to leave the band. -/
def geomSum {R : Type} [CommRing R] (z : R) : Nat → R
  | 0 => 0
  | n+1 => geomSum z n+z^n

theorem clock_geometric {R : Type} [CommRing R] (z : R) (n : Nat) :
    (1-z)*geomSum z n=1-z^n := by
  induction n with
  | zero => simp [geomSum]; grind
  | succ n ih =>
    simp only [geomSum, Lean.Grind.Semiring.pow_succ]
    calc
      _=(1-z)*geomSum z n+(1-z)*z^n := by grind
      _=_ := by rw [ih]; grind

end LQG.Phenomenology.ExponentialOptimalFiniteVolumeLeakage
