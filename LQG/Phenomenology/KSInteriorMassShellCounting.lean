import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.KSInteriorMassShellCounting

/-! Finite identities used in exact constant-length Schwarzschild
interior mass-shell count. Birman--Schwinger and five-diagonal Weyl
asymptotic are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The actual negative-volume block symbol has two competing
terms with a common scaled n factor. -/
theorem actual_symbol_factor (κ x s l a:R) :
    κ^2*x^2*s^2-2*l*κ*x*s+κ^2*x^2*a^2 =
      κ*x*(κ*x*(s^2+a^2)-2*l*s) := by grind

/-- Zero constraint crossing derivative on the original shell. -/
theorem root_derivative_identity (E m l b:R)
    (hz:E+2*m*l*b=0) : m*(2*l*b)= -E := by grind

/-- Mass-shell normalization of the compact Birman--Schwinger
eigenvalue, without division by a potentially vanishing factor. -/
theorem mass_root_normalization (m l k a:R) (h:2*m*l*k=1) :
    a-2*m*l*k*a=0 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem transversal_mass_crossing (E m l b:R)
    (hE:0<E) (hm:0<m) (hz:E+2*m*l*b=0) :
    2*l*b<0 := by
  by_cases hn : 2*l*b<0
  · exact hn
  · exfalso
    have hp : 0≤2*l*b := by grind
    have hmp : 0≤m*(2*l*b) := OrderedRing.mul_nonneg (by grind) hp
    have hd := root_derivative_identity E m l b hz
    grind

end OrderedField
end LQG.Phenomenology.KSInteriorMassShellCounting
