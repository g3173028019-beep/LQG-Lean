import Std

namespace LQG.Canonical.CubicDustResonantVolumeMeter

/-- At scale h=x² the total normalized energy contains the
cosmological volume L v/3 and the bounded curvature h*c. -/
theorem energyDifference (L h v w c d : Rat)
    (he : L*v/3+h*c=L*w/3+h*d) :
    L*(w-v)=3*h*(c-d) := by grind

/-- A coarse time average cancels the common conserved energy first;
no measurement of two mutually incompatible sharp quantities is used. -/
theorem commonMass (a b d m : Rat) :
    (m-a)-(m-b)=b-a ∧ (m-a)-(m-d)-((m-b)-(m-d))=b-a := by
  constructor <;> grind

/-- At zero initial detuning, converting phase potential to kinetic
energy fixes the amplitude of the volume dip at the first crossing. -/
theorem potentialReadout (k r w c c0 : Rat)
    (con : (k*r)^2/2+w*(1-c)=w*(1-c0)) :
    2*w*(c-c0)=(k*r)^2 := by grind

theorem quarterHalf (a : Rat) :
    a*(1-0)=a ∧ a*(0-0)=0 := by constructor <;> grind

end LQG.Canonical.CubicDustResonantVolumeMeter
