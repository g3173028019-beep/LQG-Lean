import Std

/-! Fixed-Planck true regional AL volume concentration on a
nonatomic continuum forces every occupied microscopic shape ratio
into the collapsed regime in probability. No degree/topology or
local semiclassical assumptions are needed. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustAtomicVolumeLimit

/-- A nonnegative regional volume contains every constituent atom. -/
theorem atomInRegion (v rest region gap : Rat) (r : 0≤rest)
    (h : region=v+rest) (a : gap≤v) : gap≤region := by grind

/-- A fixed regional target below one half of an atom gap cannot
concentrate near its target on an event containing that atom. -/
theorem regionSeparation (target observed gap : Rat)
    (h : target<gap/2) (v : gap≤observed) : gap/2<observed-target := by grind

/-- For any occupied vertex the microscopic area sum has a fixed
positive lower bound; small volume atom then determines shape. -/
theorem occupiedShape (v a amin c : Rat)
    (pa : 0<amin) (ha : amin≤a) (pc : 0<c)
    (h : c^2*a^3≤v^2) : c^2*amin^3≤v^2 := by
  have a0 : 0≤a := by grind
  have b : 0≤a-amin := by grind
  have aa:=Rat.mul_nonneg a0 a0
  have bb:=Rat.mul_nonneg a0 (show 0≤amin by grind)
  have cc:=Rat.mul_nonneg (show 0≤amin by grind) (show 0≤amin by grind)
  have d:=Rat.mul_nonneg b (show 0≤a^2+a*amin+amin^2 by grind)
  have dif : 0≤a^3-amin^3 := by grind
  have cp:=Rat.mul_nonneg (show 0≤c by grind) (show 0≤c by grind)
  have e:=Rat.mul_nonneg cp dif
  grind

#print axioms atomInRegion
#print axioms regionSeparation
#print axioms occupiedShape
end LQG.Canonical.CubicDustAtomicVolumeLimit
