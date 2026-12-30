import Std

namespace LQG.Canonical.CubicDustStandingClockFocus

/-- For diagonal rates (a,b+p,b-p), sigma²=(1/2)tr[(H-theta/3)^2]. -/
theorem shearSplit (a b p : Rat) :
    ((a-(a+2*b)/3)^2 + (b+p-(a+2*b)/3)^2 +
      (b-p-(a+2*b)/3)^2)/2 = (a-b)^2/3+p^2 := by grind

/-- E=ell'^2/2-alpha/ell; here we check its exact derivative times
ell² using the proper-time Raychaudhuri acceleration, not a linearization.
'shearSq' is sigma² (already the square). -/
theorem escapeDerivative (ell vel acc alpha shearSq : Rat)
    (ha : ell^2*acc = -alpha-(2/3)*shearSq*ell^3) :
    ell^2*(vel*acc)+alpha*vel = -(2/3)*shearSq*ell^3*vel := by
  calc
    _=vel*(ell^2*acc)+alpha*vel := by grind
    _=_ := by rw [ha]; grind

/-- The ADM constraint implies E/ell²=(2sigma²-R)/12,
where Hloc=theta/3. -/
theorem markedEscape (Hloc scalar shearSq kRho : Rat)
    (hc : kRho=scalar+6*Hloc^2-2*shearSq) :
    Hloc^2/2-kRho/12 = (2*shearSq-scalar)/12 := by rw [hc]; grind

/-- At a simple zero of the initial pure tensor rate, the generated
B_xx coefficient is -j/2, while 2(P_x)^2 contributes 2j.
The material longitudinal/transverse shear rate is their sum. -/
theorem nodalRicciCoefficient (j : Rat) :
    -j^2/2 + 2*j^2 = 3*j^2/2 := by grind

/-- A rate 3j²/2 times s² integrates to D=j²s³/2. -/
theorem nodalRate (j : Rat) : 3*(j^2/2)=(3/2)*j^2 := by grind

/-- Pure-velocity sinusoid at its symmetry-fixed node: the delay
of shear makes the escape deficit fourth order in the input. -/
theorem nodalQuarticDeficit (H j : Rat) :
    (2/3)*H*((j^2/2)^2/3) = 7*(H*j^4/126) := by grind

/-- For a pure spatial-strain crest, sigma² starts two proper-time
orders earlier and is quadratic in the incoming strain. -/
theorem crestQuadraticDeficit (H j : Rat) :
    (2/3)*H*j^2 = 3*(2*H*j^2/9) := by grind

/-- Positive comparison scale ell=a(1-c), velocity=sqrt(alpha/a)
sin(u)/(1-c): this equality is the conserved negative Kepler energy
after multiplying through by 2 a (1-c)^2. -/
theorem boundCycloid (alpha co si : Rat) (hc : co^2+si^2=1) :
    alpha*si^2-2*alpha*(1-co) = -alpha*(1-co)^2 := by
  have h : si^2=1-co^2 := by grind
  rw [h]
  grind

end LQG.Canonical.CubicDustStandingClockFocus
