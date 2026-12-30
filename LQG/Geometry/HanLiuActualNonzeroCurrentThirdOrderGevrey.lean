import LQG.Geometry.HanLiuActualNonzeroCurrentHalfOrderGevrey
import LQG.Geometry.HanLiuActualNonuniformRoughRelativeMetric

/-! The original wave's elliptic spatial recovery supplies
one additional true metric derivative. In the corrected
velocity system the nonzero-current feedback requires only a
third spatial derivative of Gevrey radius damping. -/
namespace LQG.Geometry.HanLiuActualNonzeroCurrentThirdOrderGevrey
open Lean.Grind

inductive Field
  | geometryRecovered | geometryVelocity | geometrySecond
  | referenceVelocity | referenceCurrent | referenceDensity
  deriving DecidableEq

/-- Index offsets in thirds relative to m: H is recovered
elliptically at m+2, W has m+1, Z has m, and the three
reference transports have m+4/3,m+2/3,m. -/
def relativeOrder : Field → Nat
  | .geometryRecovered => 6
  | .geometryVelocity => 3
  | .geometrySecond => 0
  | .referenceVelocity => 4
  | .referenceCurrent => 2
  | .referenceDensity => 0

/-- Actual lower rows after differentiating the real wave
once in time and substituting the three reference rows.
The wave's own spatial principal part is not listed. -/
def lower : Field → Field → Option Nat
  | .geometrySecond, .geometryRecovered => some 6
  | .geometrySecond, .geometryVelocity => some 0
  | .geometrySecond, .geometrySecond => some 0
  | .geometrySecond, .referenceVelocity => some 3
  | .geometrySecond, .referenceCurrent => some 3
  | .geometrySecond, .referenceDensity => some 0
  | .referenceVelocity, .geometryRecovered => some 3
  | .referenceVelocity, .geometryVelocity => some 0
  | .referenceVelocity, .referenceVelocity => some 0
  | .referenceCurrent, .geometryRecovered => some 3
  | .referenceCurrent, .geometryVelocity => some 0
  | .referenceCurrent, .referenceVelocity => some 3
  | .referenceCurrent, .referenceCurrent => some 0
  | .referenceDensity, .geometryRecovered => some 3
  | .referenceDensity, .geometryVelocity => some 0
  | .referenceDensity, .referenceVelocity => some 3
  | .referenceDensity, .referenceCurrent => some 3
  | .referenceDensity, .referenceDensity => some 0
  | _, _ => none

theorem trueThirdDerivativeBudget (row field : Field) (d : Nat)
    (h : lower row field=some d) :
    relativeOrder row+d≤relativeOrder field+1 := by
  cases row <;> cases field <;> simp [lower] at h <;>
    simp [relativeOrder] <;> omega

theorem genuineTightRows :
    relativeOrder Field.referenceVelocity+3-relativeOrder Field.geometryRecovered=1 ∧
    relativeOrder Field.referenceCurrent+3-relativeOrder Field.referenceVelocity=1 ∧
    relativeOrder Field.referenceDensity+3-relativeOrder Field.referenceCurrent=1 ∧
    relativeOrder Field.geometrySecond+3-relativeOrder Field.referenceCurrent=1 := by
  decide

theorem recoveryIndex (m α : Rat) :
    (m+α/2)+2=m+2+α/2 := by grind

theorem lessThanElliptic (m α : Rat) (ha : α<1) :
    m+1+α<m+2 := by grind

theorem splitThirdLoss (m src d α : Rat)
    (hl : m+d-src≤1/3) (ha : 1/3≤α) :
    m-α/2+d≤src+α/2 := by grind

theorem absorbEllipticRemainder (L h lower ε C : Rat)
    (h1 : h≤L+ε*h+C*lower) (h2 : ε≤1/2) (hh : 0≤h) :
    h≤2*(L+C*lower) := by
  have hp := Rat.mul_le_mul_of_nonneg_right h2 hh
  grind

theorem largerRegularity (s α : Rat) (hs : 1<s)
    (h3 : s≤3) (hinv : s*α=1) : 1/3≤α ∧ α<1 := by
  have hp : 0<s := by grind
  have hpos : 0<α := by
    rw [← Rat.mul_pos_iff_of_pos_left hp,hinv]
    decide
  have hle : s*α≤3*α := Rat.mul_le_mul_of_nonneg_right h3 (by grind)
  have hlt : 1*α<s*α := Rat.mul_lt_mul_of_pos_right hs hpos
  grind

end LQG.Geometry.HanLiuActualNonzeroCurrentThirdOrderGevrey
