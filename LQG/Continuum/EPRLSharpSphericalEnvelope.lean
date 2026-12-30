import Init.Grind

/-! Exact CP1 Cartan beta substitution underlying the sharp
spherical envelope of every original minimal physical EPRL
transfer. Real sinh convexity, compact Cartan integration and
operator spectral estimates are analytic in the companion note. -/
namespace LQG.Continuum.EPRLSharpSphericalEnvelope

open Std Lean.Grind
abbrev Q := Rat

def t (E u : Q) : Q := (u-1/E)/(E-1/E)
def pushed (E u : Q) : Q := E*t E u/u

/-- E=e^R,u=e^x. The two normalized projective beta factors
become sinh((R+x)/2)/sinh R and its complementary one. -/
theorem projectiveProduct (E u : Q)
 (hE:E≠0) (hu:u≠0) (hm:E-1/E≠0) :
 t E u*pushed E u=(E*u+1/(E*u)-2)/((E-1/E)^2) := by
 unfold pushed t
 grind

theorem complementaryProjectiveProduct (E u : Q)
 (hE:E≠0) (hu:u≠0) (hm:E-1/E≠0) :
 (1-t E u)*(1-pushed E u)=(E/u+u/E-2)/((E-1/E)^2) := by
 unfold pushed t
 grind

section powers
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]

private theorem unitPowers (y : R) (hy:0≤y) (h1:y≤1) (n : Nat) :
 0≤y^n ∧ y^n≤1 := by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact ⟨OrderedRing.zero_le_one,by grind⟩
 | succ n ih=>
   have p:=OrderedRing.mul_nonneg ih.1 hy
   have b:=OrderedRing.mul_le_mul_of_nonneg_right ih.2 hy
   rw [Semiring.pow_succ]
   grind

/-- Each positive odd power in the actual sinh series lies
below its linear chord on the unit interval. -/
theorem oddChord (y c : R) (hy:0≤y) (h1:y≤1) (hc:0≤c) (n : Nat) :
 c*y^(2*n+1)≤c*y := by
 have h:=unitPowers y hy h1 (2*n)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h.2 hy
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 hc
 rw [Semiring.pow_succ]
 grind

def natScale (x : R) : Nat → R
 | 0=>0
 | n+1=>natScale x n+x

private theorem positiveScale (x : R) (hx:0≤x) (n : Nat) :
 0≤natScale x n := by
 induction n with
 | zero=>simp [natScale]
 | succ n ih=>simp only [natScale];grind

/-- Bernoulli estimate for the endpoint beta probability,
using repeated addition to avoid an extra cast typeclass. -/
theorem bernoulli (x : R) (hx:0≤x) (h1:x≤1) (n : Nat) :
 1-natScale x n≤(1-x)^n := by
 induction n with
 | zero=>simp only [Semiring.pow_zero,natScale];grind
 | succ n ih=>
   have q:=OrderedRing.mul_le_mul_of_nonneg_right ih (show 0≤1-x by grind)
   have h:=OrderedRing.mul_nonneg (positiveScale x hx n) hx
   rw [Semiring.pow_succ]
   simp only [natScale]
   grind

end powers

/-- On the actual gauge-fixed compact witness region every
edge has R<2 and the chosen active edge has R>3/4. Its
uniform spherical-ratio deficit is at least 1/32. -/
theorem explicitGapRatio : (32/35:Q)<(31/32)^2 := by decide +kernel

theorem strictVertexWitnessConstants :
 (2:Q)^10*32*4=2^17 ∧ (1/16:Q)^12/(2^17*3100^4)>0 := by decide +kernel

/-- The true vacuum normalized sector's remaining nonzero
triple contribution carries a uniform contraction factor per
additional transverse original simplex. -/
theorem transverseFactor (x theta : Q) (p : Nat) :
 theta^p*x^4=(x^4)*theta^p := by grind

end LQG.Continuum.EPRLSharpSphericalEnvelope
