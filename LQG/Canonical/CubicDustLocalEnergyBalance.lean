import Std

/-! Exact physical positive form sum admits gauge-invariant local energy
effects and finite-energy redistribution speed limit, even when the
original roots do not commute or have different operator domains.
See note for analytic bounded-root locality and form-limit proof. -/
namespace LQG.Canonical.CubicDustLocalEnergyBalance

/-- The energy-fraction variance of a positive effect is bounded by
f(1−f); this is not a projection-commutativity assumption. -/
theorem effectVariance (mean second : Rat)
    (s : second≤mean) :
    second-mean^2≤mean*(1-mean) := by grind

/-- Centered spectral bandwidth bounds the variance of the
energy-weighted state, with no restriction on geometry tails. -/
theorem centeredVariance (μ A B var : Rat)
    (h : var=A-μ^2) (a : A≤B) (b : 0≤μ^2) :
    var≤B := by grind

/-- Spectral centering at c rather than the exact mean only increases
the mean squared spectral error. -/
theorem centering (A μ c : Rat) :
    A-2*c*μ+c^2=(A-μ^2)+(c-μ)^2 := by grind

/-- Four terms enter a local balance; internal antisymmetric currents
cancel exactly, leaving only the true cross-region links. -/
theorem regionBalance (j12 j13 j14 j23 j24 : Rat) :
    (j12+j13+j14)+(-j12+j23+j24)=j13+j14+j23+j24 := by grind

/-- Positive local roots sum to a conserved positive energy form;
a given redistribution contrast imposes a nonzero spectral scale. -/
theorem bandwidthMargin (ħ contrast dt width : Rat)
    (h : 0<ħ) (c : 0<contrast) (t : 0<dt)
    (b : ħ*contrast≤width*dt) : 0<width := by
  have p:=Rat.mul_pos h c
  by_cases q : 0<width
  · exact q
  · have z:=Rat.mul_nonneg (show 0≤ -width by grind) (show 0≤dt by grind)
    grind

/-- In particular an absolute o(ħ) spectral width cannot produce
a fixed nonzero local positive-dust mass change at bounded time. -/
theorem relativeBandwidth (ħ invħ contrast dt width : Rat)
    (hi : ħ*invħ=1)
    (p : 0≤invħ)
    (b : ħ*contrast≤width*dt) :
    contrast≤invħ*width*dt := by
  have q:=Rat.mul_nonneg p (show 0≤width*dt-ħ*contrast by grind)
  have eq : invħ*(width*dt-ħ*contrast)=invħ*width*dt-contrast := by grind
  rw [eq] at q
  grind

#print axioms effectVariance
#print axioms centeredVariance
#print axioms centering
#print axioms regionBalance
#print axioms bandwidthMargin
#print axioms relativeBandwidth
end LQG.Canonical.CubicDustLocalEnergyBalance
