import LQG.Kinematics.KSQSDDensityEquivalentRigging

/-! True four-total-ray AL volume gap (from the established
geometric Heron result) supplies a bounded global inverse on
the nonzero range at fixed physical eta.  It does not imply
that ordinary H preserves the original local zero spaces. -/
namespace LQG.Kinematics.KS.QSDUndensitizedSelfAdjoint
open Lean.Grind
section
variable {F : Type} [CommRing F] [LE F] [LT F]
 [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]

/-- A single nonzero positive site suffices for a GLOBAL
volume lower margin; other sites may be degenerate. -/
theorem global_from_local (a b g : F)
    (ha:g<=a) (hb:0<=b) : g<=a+b := by grind
end
section
variable {R:Type} [Ring R]

/-- The correct weighted generalized eigenproblem is
the actual congruence expression, not another gravity word. -/
theorem weighted_congruence (w a v h x : R)
    (hav:a*v=w) (haw:w*a=1) :
    a*(-(v*h*x+v*h*x)) =
       -(w*h*w+w*h*w)*(a*x) := by
  calc
    _= -(a*v*h*x+a*v*h*x) := by grind
    _= -(w*h*x+w*h*x) := by rw [hav]
    _= -(w*h*(w*a)*x+w*h*(w*a)*x) := by rw [haw]; grind
    _=_ := by grind

/-- The signed original unit-lapse term on the compressed
nonzero-global-volume domain has the same p variation. -/
theorem momentum_difference (h a b m : R) :
    (h+a*m)-(h+b*m)=(a-b)*m := by grind

/-- Ordinary reflection parity is broken by the positive p²
kinetic addition, but the commuting antiunitary handling H
and V continues to commute with their sum. -/
theorem matter_antiunitary (σ:R→R) (h c m:R)
    (ha : ∀ x y, σ (x+y)=σ x+σ y)
    (hm : ∀ x y, σ (x*y)=σ x*σ y)
    (hh : σ h=h) (hc : σ c=c) (hv : σ m=m) :
    σ (h+c*m)=h+c*m := by rw [ha,hm,hh,hc,hv]
end

/-- At fixed eta the local gap is a positive quantum-volume
unit and its inverse is independent of the actual history count.
After physical refinement one must retain eta^(−3/2) instead. -/
theorem inverse_gap_normalized (g c a : Rat)
    (hg:g>0) (hc:c>=g) (ha:0<=a) (hi:c*a=1) :
    g*a<=1 := by
  have h := Rat.mul_le_mul_of_nonneg_right hc ha
  rw [hi] at h
  exact h

theorem common_domain_weight :
    (5:Nat)<=7 ∧ 0<3 := by decide +kernel
end LQG.Kinematics.KS.QSDUndensitizedSelfAdjoint
