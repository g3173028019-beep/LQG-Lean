import Lean
import Std

/-! Finite geometry/parity guards for the original global
zero-equator reflection-positive scalar sector. Analytic
physical half contraction is in the companion. -/
namespace LQG.SpinFoam.NativeZeroEquatorGlobalReflection
open Lean.Grind Std

/-- Distinct ordered primitive intervals can meet the transverse
equality plane only at a common endpoint, if at all.
This is the cleared interval bound for base indices p<q. -/
theorem off_diagonal_plane (p q u v : Int)
    (hp : p<q) (hu : p≤u) (hu' : u≤p+1)
    (hv : q≤v) (hv' : v≤q+1) (h : u=v) :
    u=p+1 ∧ v=q ∧ q=p+1 := by omega

/-- Removing the two fixed-direction signs leaves exactly
the two swapped-direction parity factors, one in each half. -/
theorem residual_facet_phase (a b c d : Int)
    (hc : c*c=1) (hd : d*d=1) :
    (a*b*c*d)*(c*d)=a*b := by
  calc
    (a*b*c*d)*(c*d) = (a*b)*(c*c)*(d*d) := by grind
    _ = a*b := by rw [hc,hd]; simp

#print axioms off_diagonal_plane
#print axioms residual_facet_phase
end LQG.SpinFoam.NativeZeroEquatorGlobalReflection
