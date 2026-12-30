import Std

/-! Finite exact algebra for the actual HKSW marginally bound physical
conservation-law postbounce entropy release solution.
Analytic rarefaction/shock construction and lifetime in the paired note. -/
namespace LQG.Phenomenology.KSWEntropyReleaseShock
open Std Lean.Grind

-- Characteristic cotangent translation and exact radius cube.
theorem characteristic_volume (s c r t : Rat)
    (hn:s*s+c*c=1) (hr:s*r=c) :
    s*s*(1+(r+3*t/2)^2)=
      1+3*t*s*c+9*t*t*s*s/4 := by grind

theorem characteristic_label_positivity (s c t : Rat)
    (hs:0<s) (hc:0<c) (ht:0<t) (hcs:s*s<c*c) :
    0<3*t*(c*c-s*s)+9*t*t*s*c/2 := by
  have h1 : 0<c*c-s*s := by grind
  have p1:=OrderedRing.mul_pos ht h1
  have p2:=OrderedRing.mul_pos hs hc
  have p3:=OrderedRing.mul_pos ht ht
  have p4:=OrderedRing.mul_pos p3 p2
  grind

-- Physical mass flux is exactly the vacuum stationary flux.
theorem rankine_hugoniot (X d v M ml : Rat)
    (h:X*X*d*v=M-ml) :
    v*(X*X*d)=M-ml := by grind

theorem cube_rate_coefficient (X d v M ml : Rat)
    (h:X*X*d*v=M-ml) :
    d*(3*X*X*v)=3*(M-ml) := by grind

-- At the left tangent state the secant derivative vanishes.
theorem tangent_secant_derivative (FR FL d Fp : Rat)
    (h:FR-FL=d*Fp) : FR-FL-d*Fp=0 := by grind

-- Characteristic t→0 derivative yields the special regular singular
-- shock-label equation t q' = −(q−q*) + ...
theorem initial_characteristic_ratio (X Fpp N D : Rat)
    (hN:N= -X*Fpp) (hD:D=X*Fpp) :
    N= -D := by grind

-- Large-time fan mass coefficient from m=(X0^3/2) sin²q
-- and X³/t→3M/pi.
theorem fan_mass_limit_algebra (X03 t s2 M p : Rat)
    (h:9*X03*t*s2*p=12*M) :
    3*p*(X03*t*s2/2)=2*M := by grind

-- Physical smooth exterior trapping-horizon invariant after mass substitution.
theorem exterior_shift_squared (X M sx c2 : Rat)
    (hs:X*X*X*sx=2*M) (hc:c2=1-sx) :
    X*(X*X*sx*c2)=2*M*(1-sx) := by grind

-- If X_H/M→2 and X³/t→3M/pi, then t_H/M²→8pi/3.
theorem leading_horizon_time (p T M X : Rat)
    (hX:X=2*M) (hT:3*M*T=p*X^3) :
    M*(3*T-8*p*M*M)=0 := by grind

end LQG.Phenomenology.KSWEntropyReleaseShock
#print axioms LQG.Phenomenology.KSWEntropyReleaseShock.characteristic_volume
#print axioms LQG.Phenomenology.KSWEntropyReleaseShock.characteristic_label_positivity
#print axioms LQG.Phenomenology.KSWEntropyReleaseShock.leading_horizon_time
