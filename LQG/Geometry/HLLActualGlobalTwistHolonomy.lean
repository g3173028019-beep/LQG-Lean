import LQG.Geometry.HLLActualTwistedTorusMaterialSector

/-! The true twisted T² sector has a global geometric
holonomy modulus. Its actual rate is paired with the
conserved twist energy, and flat zero-twist examples
distinguish real global length spectra. -/
namespace LQG.Geometry.HLLActualGlobalTwistHolonomy
open Lean.Grind

theorem twistRateEnergy (κ A B quadratic : Rat)
    (hb : B≠0) :
    κ*A/B^4*quadratic=2*(κ*A*quadratic/(2*B^4)) := by grind

theorem localChargeRatePositive (κ A B quadratic : Rat)
    (hk : 0<κ) (ha : 0<A) (hb : 0<B) (hq : 0<quadratic) :
    0<κ*A/B^4*quadratic := by
  have h2 := Rat.mul_pos hb hb
  have h4 := Rat.mul_pos h2 h2
  have hden : 0<B^4 := by grind
  rw [Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hk ha) (Rat.inv_pos.mpr hden)) hq

theorem localConnectionVelocity (κ A B : Rat) (hb : B≠0) :
    κ*A/B^4*0=0 := by grind

def markedLengthSquared (A g n m W : Rat) : Rat :=
    A^2*n^2 + g*(m+n*W)^2

theorem actualMarkedCycle :
    markedLengthSquared 1 1 1 0 0=1 ∧
    markedLengthSquared 1 1 1 0 (1/2)=5/4 := by
  unfold markedLengthSquared
  grind

theorem halfShearNoUnitCycle (m : Int) :
    1 < (1:Rat)+((m:Rat)+1/2)^2 := by
  by_cases hp : 0≤m
  · have hpR : ((0:Int):Rat)≤(m:Rat) := Rat.intCast_le_intCast.mpr hp
    have hm : 0<(m:Rat)+1/2 := by grind
    have hh := Rat.mul_pos hm hm
    grind
  · have hn : m≤ -1 := by omega
    have hnR : (m:Rat)≤((-1:Int):Rat) := Rat.intCast_le_intCast.mpr hn
    have hm : 0< -((m:Rat)+1/2) := by grind
    have hh := Rat.mul_pos hm hm
    grind

theorem oppositeHalfShearNoUnitCycle (m : Int) :
    1 < (1:Rat)+((m:Rat)-1/2)^2 := by
  have hh := halfShearNoUnitCycle (-m)
  grind

theorem multipleBaseWinding (n : Int)
    (h : n≤ -2 ∨ 2≤n) : (4:Int)≤n*n := by
  rcases h with h|h
  · have hh : 2≤ -n := by omega
    have hh1 := Int.mul_le_mul_of_nonneg_right hh (by omega : 0≤ -n)
    have hh2 := Int.mul_le_mul_of_nonneg_left hh (by omega : 0≤ (2:Int))
    grind
  · have hh1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0≤n)
    have hh2 := Int.mul_le_mul_of_nonneg_left h (by omega : 0≤ (2:Int))
    grind

end LQG.Geometry.HLLActualGlobalTwistHolonomy
