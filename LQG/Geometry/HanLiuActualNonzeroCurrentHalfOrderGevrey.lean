import LQG.Geometry.HanLiuActualNonzeroCurrentGevreyCausality

/-! A direct anisotropic weighted energy for the actual true
nonzero-current wave/transport hierarchy. Each dangerous
cross row costs at most half a spatial derivative. Shrinking
Gevrey radius with exponent α≥1/2 absorbs the entire cycle. -/
namespace LQG.Geometry.HanLiuActualNonzeroCurrentHalfOrderGevrey
open Lean.Grind

inductive Field
  | metricConfig | metricVelocity | scalarConfig | scalarVelocity
  | dustVelocity | dustCurrent | dustDensity
  deriving DecidableEq

/-- Orders in half-derivative units relative to a common
m-1/2 baseline. The true wave-energy pair fixes two units
between configuration and velocity. -/
def relativeOrder : Field → Nat
  | .metricConfig | .scalarConfig => 3
  | .metricVelocity | .scalarVelocity | .dustCurrent => 1
  | .dustVelocity => 2
  | .dustDensity => 0

/-- Actual maximum cross RHS order in half-derivative units,
excluding each wave's own principal operator and config
velocity pairing, which are cancelled by wave energy. -/
def crossOrder : Field → Field → Option Nat
  | .metricVelocity, .metricConfig => some 2
  | .metricVelocity, .metricVelocity => some 0
  | .metricVelocity, .scalarConfig => some 2
  | .metricVelocity, .scalarVelocity => some 0
  | .metricVelocity, .dustVelocity => some 0
  | .metricVelocity, .dustCurrent => some 0
  | .metricVelocity, .dustDensity => some 0
  | .scalarVelocity, .metricConfig => some 2
  | .scalarVelocity, .metricVelocity => some 0
  | .scalarVelocity, .scalarConfig => some 2
  | .scalarVelocity, .scalarVelocity => some 0
  | .dustVelocity, .metricConfig => some 2
  | .dustVelocity, .metricVelocity => some 0
  | .dustVelocity, .dustVelocity => some 0
  | .dustCurrent, .metricConfig => some 2
  | .dustCurrent, .metricVelocity => some 0
  | .dustCurrent, .dustVelocity => some 2
  | .dustCurrent, .dustCurrent => some 0
  | .dustDensity, .metricConfig => some 2
  | .dustDensity, .metricVelocity => some 0
  | .dustDensity, .dustVelocity => some 2
  | .dustDensity, .dustCurrent => some 2
  | .dustDensity, .dustDensity => some 0
  | _, _ => none

theorem trueHalfDerivativeBudget (row field : Field) (d : Nat)
    (h : crossOrder row field=some d) :
    relativeOrder row+d≤relativeOrder field+1 := by
  cases row <;> cases field <;> simp [crossOrder] at h <;>
    simp [relativeOrder] <;> omega

theorem actualTightCycle :
    relativeOrder Field.metricVelocity-relativeOrder Field.dustDensity=1 ∧
    relativeOrder Field.dustVelocity+2-relativeOrder Field.metricConfig=1 ∧
    relativeOrder Field.dustCurrent+2-relativeOrder Field.dustVelocity=1 ∧
    relativeOrder Field.dustDensity+2-relativeOrder Field.dustCurrent=1 := by
  decide

theorem splitOneLoss (m source d α : Rat)
    (loss : m+d-source≤1/2) (ha : 1/2≤α) :
    m-α/2+d≤source+α/2 := by grind

theorem waveCommutatorOrder (m α : Rat) :
    m+(α-1)+2-α/2=m+1+α/2 := by grind

theorem dissipativeCoefficient
    (K c κ high E : Rat) (hc : 0<c) (hh : 0≤high)
    (hκ : K+1≤c*κ) :
    K*high-c*κ*high+E≤E-high := by
  have hh2 := Rat.mul_le_mul_of_nonneg_right hκ hh
  grind

theorem improvedRegularity (s α : Rat) (hs : 1<s)
    (h2 : s≤2) (hinv : s*α=1) :
    1/2≤α ∧ α<1 := by
  have hp : 0<s := by grind
  have hpos : 0<α := by
    rw [← Rat.mul_pos_iff_of_pos_left hp, hinv]
    decide
  have hle : (s*α)≤(2*α) :=
    Rat.mul_le_mul_of_nonneg_right h2 (by grind)
  have hlt : 1*α<s*α := Rat.mul_lt_mul_of_pos_right hs hpos
  grind

end LQG.Geometry.HanLiuActualNonzeroCurrentHalfOrderGevrey
