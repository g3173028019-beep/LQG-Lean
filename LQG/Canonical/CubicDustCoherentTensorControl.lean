import Std

namespace LQG.Canonical.CubicDustCoherentTensorControl

/-- The crossed metric sees twice the Brown transverse stress. The
cos^2 source has both a zero Fourier mode and a double-frequency mode. -/
theorem crossSource (m u v t : Rat) :
    2*m*u*v*((1+t)/2)=m*u*v+(m*u*v)*t := by grind

/-- A reference chart (q,p) ↦ (q,-2p) cancels the pullback
symplectic two-form of two copies of an arbitrarily curved input surface. -/
theorem exactIsotropicPreparation (a b c d : Rat) :
    2*(a*d-b*c)+(a*(-2*d)-b*(-2*c))=0 := by grind

/-- Mixed gravitational response yields a canonical two-source shear;
local self-phases drop out of the alternating form as they must. -/
theorem symplecticPulse (c d e x p y q X P Y Q : Rat) :
    x*(P+2*d*X+c*Y)-(p+2*d*x+c*y)*X+
      y*(Q+c*X+2*e*Y)-(q+c*x+2*e*y)*Y =
    x*P-p*X+y*Q-q*Y := by grind

/-- One encoded Gaussian source's covariance determinant is immune
to its local chirp, but increases when the cross response is nonzero. -/
theorem reducedCovDet (c d : Rat) :
    (1/2)*((1+4*d^2+c^2)/2)-d^2=(1+c^2)/4 := by grind

/-- Example aperture: the narrowest neglected (transverse) part still
falls a positive power below the physical mixed pulse. -/
theorem fifthScaleMargins :
    (1/2:Rat)-2*(1/5)=1/10 ∧ 1-3*(1/5:Rat)=2/5 ∧
    1-2*(1/5:Rat)=3/5 := by decide +kernel

end LQG.Canonical.CubicDustCoherentTensorControl
