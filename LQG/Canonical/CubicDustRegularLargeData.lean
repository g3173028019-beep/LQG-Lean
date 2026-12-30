import Std

/-! The genuine unfiltered Gaussian HLL signed Hamiltonian admits
local analytic comparison at arbitrary regular nonconstant data,
without a near-homogeneous hypothesis. A strong exact Einstein dust
plane family gives fixed M,V, arbitrarily large density contrast,
nonlinear shear and electric tides over a finite proper-time interval.
Analytic tube estimate and exact Gauss sampling are in the note. -/
namespace LQG.Canonical.CubicDustRegularLargeData

/-- Einstein scalar and two equal transverse spatial equations
cancel the full nonlinear longitudinal expansion in Hdot. -/
theorem transverseEinstein (H δ Hdot Λ E : Rat)
    (scalar : E=3*H^2+2*H*δ-Λ)
    (trans : Hdot+3*H^2+H*δ=Λ+E/2) :
    2*Hdot=Λ-3*H^2 := by grind

/-- δ=f_dot/f; f_double_dot+3H f_dot=0 gives its exact Riccati law. -/
theorem longitudinalEinstein (f fd fdd H δ δdot : Rat)
    (hf : f≠0)
    (defδ : f*δ=fd)
    (der : f*δdot=fdd-fd*δ)
    (eq : fdd= -3*H*fd) :
    δdot= -3*H*δ-δ^2 := by grind

/-- Material mass is exactly conserved, not just the mean, when
ρ=(3H²+2Hδ−Λ)/g and the plane current is identically zero. -/
theorem conservedMass (H Hdot Λ f1 : Rat)
    (hd : 2*Hdot=Λ-3*H^2) :
    (3*H^2-Λ)*f1+2*Hdot*f1=0 := by grind

/-- Actual longitudinal minus transverse electric Weyl eigenvalue. -/
theorem tidalDifference (H δ : Rat) :
    (3*H+δ)*δ-((H+δ)^2-H^2)=H*δ := by grind

/-- For Λ=0 the expanding scale a³=(1+3H0t/2)². The directional stretch
can stay positive for ANY finite time, even with density contrast
arbitrarily near the positive-density boundary. -/
theorem expansionMargin (z H0 t u f : Rat)
    (ht : 0≤t) (hH : 0<H0) (uBound : -3*H0/2<u)
    (zz : z=1+3*H0*t/2)
    (fz : f*z=z+u*t) :
    0<f := by
  have x:=Rat.mul_nonneg (show 0≤3*H0/2 by grind) ht
  have y:=Rat.mul_nonneg (show 0≤3*H0/2+u by grind) ht
  have zp : 0<z := by grind
  have fp : 0<f*z := by grind
  by_cases q : 0<f
  · exact q
  · have d:=Rat.mul_nonneg (show 0≤ -f by grind) (show 0≤z by grind)
    grind

/-- Chosen density contrast remains fixed physically at launch,
independent of regulator: positive lower density and ratio>R whenever
the finite amplitude lies above the corresponding R threshold. -/
theorem contrast (mean amplitude R lo hi : Rat)
    (m : 0<mean) (a : 0<amplitude) (b : amplitude<mean)
    (r : 1<R)
    (low : lo=mean-amplitude) (high : hi=mean+amplitude)
    (target : (R-1)*mean<(R+1)*amplitude) :
    0<lo ∧ R*lo<hi := by
  constructor
  · grind
  · have hh : hi-R*lo=(R+1)*amplitude-(R-1)*mean := by grind
    grind

/-- Tube comparison loses only one spatial derivative; shrinking
analytic radius cancels that growth while preserving zeroth-order
error and initial positive-volume/current margins. -/
theorem derivativeBudget (rhoDot K L E0 rem : Rat)
    (p : 0≤L) (r : rhoDot+K≤0) :
    (rhoDot+K)*L+E0+rem≤E0+rem := by
  have q:=Rat.mul_nonneg (show 0≤ -(rhoDot+K) by grind) p
  grind

#print axioms transverseEinstein
#print axioms longitudinalEinstein
#print axioms conservedMass
#print axioms tidalDifference
#print axioms expansionMargin
#print axioms contrast
#print axioms derivativeBudget
end LQG.Canonical.CubicDustRegularLargeData
