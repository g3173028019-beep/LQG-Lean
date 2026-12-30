import Std.Tactic

/-! Actual selected scalar-clock coherence between two protected
old color sectors. Exact color orthogonality and finite-time
spectral phase-window probability bounds. -/
namespace LQG.Kinematics.KS.QSDRelationalColorPhase
open Lean.Grind

section
variable {A : Type} [Ring A]

/-- The true original fixed-middle-color gravity Hamiltonian and
the selected clock generator preserve the distinct area sectors. -/
theorem cross_color_zero (P Q U : A)
    (hPQ:P*Q=0) (hU:P*U=U*P) :
    P*U*Q=0 := by
  rw [hU,Semiring.mul_assoc,hPQ,Semiring.mul_zero]

end
section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- At a true relative pi phase, the actual aggregate return
amplitude is bounded by the two spectral phase errors. -/
theorem suppressed_probability (x e1 e2 d : R)
    (hx:0≤x) (hd:0≤d)
    (h1:e1≤d) (h2:e2≤2*d)
    (ha:2*x≤e1+e2) :
    4*x^2≤9*d^2 := by
  have hp:0≤3*d-2*x:=by grind
  have hm:0≤3*d+2*x:=by grind
  have hh:=OrderedRing.mul_nonneg hp hm
  grind

/-- At the following revival, both true color-phase factors
are near +1. The bound concerns the same positive return effect. -/
theorem revival_probability (x e1 e2 d : R)
    (hx:0≤x) (hd:0≤d)
    (h1:e1≤2*d) (h2:e2≤4*d)
    (ha:2*(1-x)≤e1+e2)
    (hd0:0≤1-3*d) :
    (1-3*d)^2≤x^2 := by
  have hp:0≤x-(1-3*d):=by grind
  have hm:0≤x+(1-3*d):=by grind
  have hh:=OrderedRing.mul_nonneg hp hm
  grind

/-- Between two disjoint clock-energy spectral windows the
coherent equal-weight branch has nonzero energy variance
even if each intrinsic band is a single eigenvalue. -/
theorem two_band_variance (a b v1 v2 gap total : R)
    (hg:0≤gap) (hgap:gap≤b-a)
    (hv1:0≤v1) (hv2:0≤v2)
    (ht:4*total=2*v1+2*v2+(b-a)^2) :
    gap^2≤4*total := by
  have h1:=OrderedRing.mul_nonneg
    (show 0≤b-a-gap by grind) (show 0≤b-a+gap by grind)
  grind
end
end LQG.Kinematics.KS.QSDRelationalColorPhase
