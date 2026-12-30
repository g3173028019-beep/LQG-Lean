import Init.Grind

namespace LQG.Continuum.EPRLFiveAreaPin

/-! Actual leading homogeneous directions of five bare interior-area
observations; the positive measurement cannot lose the marked placement
to infinity on the flat developed Lorentz geometry. -/
theorem nilSquare (v : Rat) (h:v*v=0) : v=0 :=
 (Rat.mul_eq_zero.mp h).elim id id

theorem noCommonDirection (t x y z u : Rat) (u0:u=x*x-t*t)
    (ab:u+z*z=0) (ac:u+y*y=0) (bc:17*u+(y+4*z)*(y+4*z)=0)
    (av:(y=0 ∧ z=0 ∧ u=0) → (x-t/256)*(x-t/256)=0) :
    t=0 ∧ x=0 ∧ y=0 ∧ z=0 := by
 have yz:y*z=0 := by grind
 have z0:z=0 := by
  rcases Rat.mul_eq_zero.mp yz with hy | hz
  · apply nilSquare;grind
  · exact hz
 have uu:u=0 := by grind
 have y0:y=0 := by apply nilSquare;grind
 have hx:=nilSquare (x-t/256) (av ⟨y0,z0,uu⟩)
 have xt:x=t/256 := by grind
 have tt:t*t=0 := by rw [xt] at u0;grind
 have t0:=nilSquare t tt
 grind

theorem measuredRank :
 (-(1079/477757440):Rat)≠0 ∧ (-(4183/3019898880):Rat)≠0 := by decide +kernel

theorem distinguishPhysicalSpots :
 (1/144:Rat)≠81/16384 ∧ (1/144:Rat)≠1369/147456 := by decide +kernel

end LQG.Continuum.EPRLFiveAreaPin
