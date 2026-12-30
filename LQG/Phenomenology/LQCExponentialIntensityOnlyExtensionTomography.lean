import Std.Tactic

/-! Intensity-only reconstruction of the real extension using
phase-controlled incoming data. Exact normalization ambiguity at
the first physical volume, the secondary gain test, and the unequal
heterodyne frequencies at arbitrary later volume are checked. -/
namespace LQG.Phenomenology.ExponentialIntensityOnlyExtensionTomography
open Lean.Grind

/-- If two candidate profiles yield proportional first-volume
time densities, equality of the negative twice-carrier harmonic
fixes z=c y. DC is then a quadratic with only two possibilities.
Here u=|x₁|², v=|y₁|², so no phase is lost at this step. -/
theorem gains (u v c : Rat) (dc : u+c^2*v=c*(u+v)) :
    c=1 ∨ c*v=u := by
  have h : (c-1)*(c*v-u)=0 := by grind
  grind

/-- The reflected unitary cannot have a first slot of magnitude
above its incident norm. For the lowest-volume input the apparent
training-scale ambiguity is therefore completely removed. -/
theorem unit_probe_gain (v c : Rat) (small : 0≤v) (bound1 : v≤1)
    (bound2 : c^2*v≤1) (pos : 0<c)
    (dc : 1+c^2*v=c*(1+v)) : c=1 := by
  have h := gains 1 v c dc
  rcases h with h | h
  · exact h
  · have s : c^2*v=c := by
      calc
        _=c*(c*v) := by grind
        _=_ := by rw [h]; grind
    have lim : c≤1 := by grind
    have prod := Rat.mul_nonneg (show 0≤c by grind) (show 0≤1-v by grind)
    grind

/-- If x₁ and y₁ have the same nonzero modulus, both gain roots
coincide even when other components of the input are occupied. -/
theorem equal_modulus_gain (v c : Rat) (vpos : 0<v)
    (dc : v+c^2*v=c*(v+v)) : c=1 := by
  rcases gains v v c dc with h | h
  · exact h
  · have inv := Rat.mul_inv_cancel v (by grind)
    calc
      c=c*(v*v⁻¹) := by rw [inv]; grind
      _=(c*v)*v⁻¹ := by grind
      _=1 := by rw [h,inv]

/-- The new j-th reflected carrier beats with the known incoming
1-slot at j+1 rather than j−1. These cannot alias for j≥2, even
under the complex conjugates in the real time intensity. -/
theorem fresh_harmonic (j : Int) (hj : 2≤j) :
    0<j-1 ∧ 0<j+1 ∧ j+1≠j-1 ∧ j+1≠ -(j-1) ∧ j+1≠ -(j+1) := by omega

/-- Recover a complex outgoing row from its product with a known
nonzero reference using its two Fourier quadratures, not an
assumption of access to an outgoing wavefunction phase. -/
theorem known_complex_reference (x y p q : Rat) :
    x*(x*p+y*q)-y*(x*q-y*p)=(x^2+y^2)*p ∧
    x*(x*q-y*p)+y*(x*p+y*q)=(x^2+y^2)*q := by
  constructor <;> grind

end LQG.Phenomenology.ExponentialIntensityOnlyExtensionTomography
