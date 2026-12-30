import Std

namespace LQG.Canonical.CubicDustMonochromaticGraviton

/-- In EdS the true positive V and the known mass calibrate conformal
age, since kappa*M*eta²=24a and V=a³. This age is unchanged under
the actual Lambda=0 homothety, not guessed from a random time origin. -/
theorem ageScaling (R k m eta a : Rat) (h : k*m*eta^2=24*a) :
    k*(R*m)*eta^2=24*(R*a) := by
  calc
    _=R*(k*m*eta^2) := by grind
    _=_ := by rw [h]; grind

/-- Undo the actual free tensor rotation using the measured age. This
preserves relative oscillator phases, not just number probabilities. -/
theorem phaseUndo (c s q p : Rat) (ho : c^2+s^2=1) :
    c*(c*q-s*p)+s*(s*q+c*p)=q ∧
    -s*(c*q-s*p)+c*(s*q+c*p)=p := by
  constructor
  · calc
      _=(c^2+s^2)*q := by grind
      _=_ := by rw [ho]; grind
  · calc
      _=(c^2+s^2)*p := by grind
      _=_ := by rw [ho]; grind

/-- Put the history length T=u^6. The mass band h/u^5 is wider than the
Fourier preparation width h/u^6 but narrower than the redshifted
radiation unit h*k/u^4. Scale factors cancel exactly also at fixed h0. -/
theorem subQuantumBand (u k h : Rat) (hu : u≠0) (hk : k≠0) (hh : h≠0) :
    (h/u^5)/(h/u^6)=u ∧
    (h/u^5)/(h*k/u^4)=1/(k*u) := by grind

end LQG.Canonical.CubicDustMonochromaticGraviton
