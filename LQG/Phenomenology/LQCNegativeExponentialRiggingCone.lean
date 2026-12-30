import Std.Tactic

/-! The *original* volume stencil, its centered logarithmic consistency,
and the null mass-shell geometry used for the escape-channel rigging map.
The infinite-dimensional wave operator is proved in the accompanying
analysis, not imported as an axiom into Lean. -/
namespace LQG.Phenomenology.NegativeExponentialRiggingCone
open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- Twice the real stencil on positive even-orientation volumes n≥1
after removing the fixed geometric factor in Θ. -/
def twiceStencil (n um u up : R) : R :=
  n * ((2*n+1)*(up-u) + (2*n-1)*(um-u))

/-- The weighted stencil is not the plain second difference. The
asymmetry of its links supplies the n g' term in (n ∂n)². -/
theorem stencil_decomposes (n um u up : R) :
    twiceStencil n um u up =
      2*n^2*(up-2*u+um) + n*(up-um) := by
  unfold twiceStencil
  grind

/-- Both Taylor remainders are retained, including the smaller odd
third derivative left by the unequal link strengths. -/
theorem cubic_stencil_remainder (n um u up u1 u2 u3 rm rp : R)
    (hp : 6*(up-u)=6*u1+3*u2+u3+rp)
    (hm : 6*(um-u)= -6*u1+3*u2-u3+rm) :
    6 * twiceStencil n um u up =
      12*(n*u1+n^2*u2) + 2*n*u3 +
        n*((2*n+1)*rp+(2*n-1)*rm) := by
  unfold twiceStencil
  grind

theorem logarithmic_second_derivative (n u1 u2 fx fxx : R)
    (h1 : n*u1=fx) (h2 : n^2*u2=fxx-fx) :
    n*u1+n^2*u2=fxx := by grind

/-- Source-normalization and signs: ν=4λn, γ-free difference
coefficient in Eq. (2.45). No continuum substitution in this identity. -/
theorem volume_stencil_rescale (n l um u up : R) :
    (4*l*n)*((4*l*n+2*l)*up-2*(4*l*n)*u+(4*l*n-2*l)*um)
       = 8*l^2 * twiceStencil n um u up := by
  unfold twiceStencil
  grind

def shell (c k p : R) : R := p^2-c^2*k^2
def vx (c k : R) : R := -2*c^2*k
def vphi (p : R) : R := 2*p

theorem energy_split (c k p : R) :
    shell c k p = (p-c*k)*(p+c*k) := by unfold shell; grind

theorem null_wall_speed (a c k : R) :
    vx c k + a * vphi (c*k) = 2*c*k*(a-c) := by
  unfold vx vphi
  grind

/-- The transported intercept x+cφ has zero free velocity on the
escaping branch and need not be conserved off the physical shell. -/
theorem intercept_velocity (c k p : R) :
    vx c k + c * vphi p = 2*c*(p-c*k) := by
  unfold vx vphi
  grind

/-- Determinant of the orbit/energy coordinate change on a null sheet:
the derivative in the p direction is 2p, not a constant measure. -/
theorem energy_at_displaced_momentum (c k p h : R) :
    shell c k (p+h)-shell c k p = h*(2*p+h) := by
  unfold shell
  grind

/-- The first-order field p∂k+c²k∂p is tangent to every energy
level; on p=ck its k component is precisely ck. -/
theorem boost_preserves_energy (c k p : R) :
    p*vx c k + (c^2*k)*vphi p = 0 := by
  unfold vx vphi
  grind
end Algebra

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem zero_cone_speed_signs (a c k : R) (hc : 0<c) (hk : k<0)
    (ha : c<a) : 0 < vx c k ∧ vx c k + a*vphi (c*k) < 0 := by
  have hc2 := OrderedRing.mul_pos hc hc
  have hnk : 0 < -k := by grind
  have hac : 0 < a-c := by grind
  have hx := OrderedRing.mul_pos hc2 hnk
  have h1 := OrderedRing.mul_pos hc hnk
  have hw := OrderedRing.mul_pos h1 hac
  rw [null_wall_speed]
  unfold vx
  grind

theorem no_strict_null_escape_below (a c k : R) (hc : 0<c)
    (hk : k<0) (ha : a≤c) : 0 ≤ vx c k + a * vphi (c*k) := by
  have hnk : 0 ≤ -k := by grind
  have hca : 0 ≤ c-a := by grind
  have hc' : 0 ≤ c := by grind
  have h1 := OrderedRing.mul_nonneg hc' hnk
  have h2 := OrderedRing.mul_nonneg h1 hca
  rw [null_wall_speed]
  grind
end Ordered
end LQG.Phenomenology.NegativeExponentialRiggingCone
