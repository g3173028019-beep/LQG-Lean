import Std.Tactic
/-! Fixed source, open three-dimensional actual outgoing causal
Regge family at the same nominal h. The exact cap-area Jacobian
is replayed on the real half strip in the companion. -/
namespace LQG.SpinFoam.FixedSourceCausalReggeFan
open Lean.Grind Std

/-- The three selected squared cap-area derivative rows share
denominator 4200; their exact determinant numerator is nonzero. -/
theorem cap_minor : (-(383*383*3291):Int) = -482753499 := by decide
theorem cap_minor_ne : (-(383*383*3291):Int) ≠ 0 := by decide

/-- The half measure power gains 15 interior slice face weights,
six half seam-spin face weights and six shared radial half weights. -/
theorem shared_weight_power :
    (15*2+6+6:Int) = 42 := by decide

/-- Doubled power of the genuine full positive cross coefficient:
bare squared half, original split face weights, and six
width-J^(1/4) shared-angle test norm reciprocals. -/
theorem branch_power :
    (2*(-231)+4*21+3:Int) = -375 := by decide

/-- There are order J^3 orthogonal output cap colours for one
fixed actual source. The squared Hilbert-Schmidt fan norm has
the following total exponent. -/
theorem fan_squared_power : (-375+3:Int) = -372 := by decide
theorem fan_power : (2*(-186):Int) = -372 := by decide

/-- Whole original uncut norm majorant J^5 gives the
relative Born weight of the actual output fan. -/
theorem relative_fan_squared_power :
    (-372-2*5:Int) = -382 := by decide

variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Scalar bound used for the positive spectral-window mass of
the whole output fan, not the compressed transfer. -/
theorem positive_window (m r p:K)
    (h₁:r ≤ m) (h₂:m ≤ r/2+p) : r/2 ≤ p := by grind

/-- For one fixed source (or the uniform positive fan vector),
second moment and nonnegative first moment imply positive
first-moment mass at least half the second-moment floor. -/
theorem positive_first_moment (q pos neg:K)
    (h₁:q ≤ pos+neg) (h₂:0 ≤ pos-neg) : q/2 ≤ pos := by grind

#print axioms positive_window
#print axioms positive_first_moment
end LQG.SpinFoam.FixedSourceCausalReggeFan
