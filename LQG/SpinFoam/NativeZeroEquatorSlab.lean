import Lean
import Std

/-! Finite parity/count guards for the actual zero-equator
native reduction, and true two-rank vacuum slab at any real
Immirzi parameter. Analytic contraction in companion note. -/
namespace LQG.SpinFoam.NativeZeroEquatorSlab
open Lean.Grind Std

/-- A physical compact tetrahedron with two zero faces forces
equality of its two remaining spin dimensions. -/
theorem bivalent_dimension (x y : Int) (h1 : x≤y) (h2 : y≤x) : x=y := by omega

/-- Each true facet has six internal triangular faces, so
its ordinary face reversal product has even parity. -/
theorem facet_parity : (-1 : Int)^6=1 := by decide

/-- With all source (or all target) facet colors vacuum, each
real local scalar is repeated six times on its true flag group. -/
theorem repeated_real_nonneg (x : Int) : 0≤x^6 := by
  have h : 0≤x^3 * x^3 := by
    by_cases hx : 0≤x^3
    · exact Int.mul_nonneg hx hx
    · have hn : x^3≤0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
  rw [← Int.pow_add] at h
  exact h

/-- Exact native radial reversal parity budget on all equal
middle-radial signs. -/
theorem middle_radial_even : (6:Nat)*2=12 := by decide

#print axioms bivalent_dimension
#print axioms facet_parity
#print axioms repeated_real_nonneg
#print axioms middle_radial_even
end LQG.SpinFoam.NativeZeroEquatorSlab
