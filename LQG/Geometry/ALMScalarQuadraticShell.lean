import Lean

/-! Signed shell, scalar-time Jacobian and current identities for the
densitized quadratic counterpart of the original ALM positive
pre-root. No inverse volume reordering or square-root branch
choice is hidden in these polynomials. -/
namespace LQG.Geometry.ALMScalarQuadraticShell
open Lean.Grind

theorem localScalarClock (p q C G grad : Rat)
    (ham : 2*q*C+p^2+G*grad^2=0) (gauge : grad=0) :
    p^2= -2*q*C := by rw [gauge] at ham; grind

/-- Do not lose the independent spatial equation when eliminating
the scalar gradient: this is a pointwise contracted flux version. -/
theorem quarticRoot (p cv j a grad : Rat)
    (ham : p^2+cv+a*grad^2=0) (mom : j= -p*grad) :
    p^4+cv*p^2+a*j^2=0 := by
  rw [mom]
  have h : p^2+cv= -(a*grad^2) := by grind
  calc
    _=(p^2+cv)*p^2+a*(p*grad)^2 := by grind
    _=0 := by rw [h];grind

theorem twoRealShells (p e : Rat) :
    p^2-e^2=(p-e)*(p+e) := by grind

theorem fpIncrement (p z : Rat) :
    (p+z)^2-p^2=2*p*z+z^2 := by grind

theorem binBounds (e d : Rat) :
    (e-d)^2-e^2= -(2*e*d-d^2) ∧
    (e+d)^2-e^2=2*e*d+d^2 := by constructor <;> grind

theorem minimumReach (a e d : Rat) (he : a≤e) (hd : 0≤d) :
    2*a*d-d^2≤2*e*d-d^2 ∧ 2*a*d-d^2≤2*e*d+d^2 := by
  have hp := OrderedRing.mul_nonneg (show 0≤e-a by grind) hd
  have hs := OrderedRing.sq_nonneg (a:=d)
  constructor <;> grind

theorem phaseDenom (a e p d : Rat) (ha : a≤e) (hp : e-d≤p) :
    2*a-d≤p+e := by grind

theorem excludedSignedBand (p y b : Rat) (h : y≤-b) :
    b≤p^2-y := by
  have hp := OrderedRing.sq_nonneg (a:=p)
  grind

/-- Two bin ends together give the exact Jacobian-weighted mass
for a constant test density in the shell variable. -/
theorem signedCellMeasure (p d : Rat) :
    (p+d)^2-(p-d)^2=4*p*d := by grind

/-- Opposite-frequency cross terms in the conserved Klein--Gordon
current cancel, with the other branch carrying the opposite sign. -/
theorem currentCross (e pp pm mp mm : Rat) :
    (e*pp-e*pm+e*mp-e*mm)+(e*pp+e*pm-e*mp-e*mm)=2*e*(pp-mm) := by grind

/-- Wronskian of the actual cos/sinc Cauchy transfer on a spectral
fiber, including zero frequency without dividing by it. -/
theorem causalWronskian (w co si a b u v : Rat)
    (unit : co^2+w^2*si^2=1) :
    (co*a+si*b)*(-w^2*si*u+co*v)-(-w^2*si*a+co*b)*(co*u+si*v)
      =a*v-b*u := by
  calc
    _=(co^2+w^2*si^2)*(a*v-b*u) := by grind
    _=_ := by rw [unit];grind

end LQG.Geometry.ALMScalarQuadraticShell
