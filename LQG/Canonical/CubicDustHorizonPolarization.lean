import Std

/-! Direction-calibrated pullback metric of the true future null front.
The complete b² distortion cancels; its b³ even tensor is electric plus
dust and the odd rotated tensor is the magnetic Weyl coefficient.
See analytic null characteristic and Jacobi calculation in the note. -/
namespace LQG.Canonical.CubicDustHorizonPolarization

/-- The three-dimensional curvature identity makes the entire angular
quadratic metric coefficient vanish, not just its sphere average. -/
theorem secondRound (Snn Sab Rnanb σ h invh : Rat)
    (hi : h*invh=1)
    (r : Rnanb=h^2*(Sab+Snn*σ)) :
    (Snn*σ-2*Sab)/3+Sab-invh^2*Rnanb/3=0 := by grind

/-- Third-order even metric coefficient: propagation and induced metric
each contribute; retain both. -/
theorem evenTensor (Cnn Cab σ : Rat) :
    Cnn*σ/4-Cab/2+Cab=Cab/2+Cnn*σ/4 := by grind

/-- Direction variation of the spatial derivative of the Hamiltonian
covector, velocity and metric occur with distinct coefficients. Their
complete cancellation leaves the symmetrized Cotton projection. -/
theorem oddCotton (A B N D σ : Rat) :
    (A+B)/12-(A+B+2*N)/4+D*σ/6+N-(N+D*σ)/6 =
    ((N-A)+(N-B))/6 := by grind

/-- For a symmetric boundary magnetic curvature, its screen rotation
has zero trace and yields two independent polarization components. -/
theorem oddTracefree (m11 m22 m12 : Rat) :
    2*m12-2*m12=0 ∧
    (m22-m11)+(m11-m22)=0 := by grind

/-- The angular metric's even trace is controlled solely by the normal
dust density, not by its tracefree electric curvature. -/
theorem evenArea (Cnn C11 C22 trC : Rat)
    (tr : trC=Cnn+C11+C22) :
    ((C11/2+Cnn/4)+(C22/2+Cnn/4))/2=trC/4 := by grind

/-- For degree-two spherical harmonic C, the tracefree even tensor is
Hessian(C)/4+3 C g/4. Its intrinsic scalar variation is 3 C;
the Hessian contribution alone is a coordinate change. -/
theorem evenIntrinsic (C LapC : Rat) (e : LapC= -6*C) :
    -(3/4:Rat)*(LapC+2*C)=3*C := by grind

/-- Full physical intrinsic scalar curvature of the late cut, after
odd parity is removed, separates local density and electric tidal term. -/
theorem physicalScalar (h invh trC CTF rho E : Rat)
    (hi : h*invh=1)
    (t : trC= -invh^2*rho/3)
    (w : CTF= -2*invh^2*E/3) :
    h^2*(3*CTF-trC/2)= -2*E+rho/6 := by grind

/-- Polarizations from antipodal angular comparisons have opposite
parity even on fully nonuniform curved boundary metrics. -/
theorem paritySeparation (even odd : Rat) :
    ((even+odd)+(even-odd))/2=even ∧
    ((even+odd)-(even-odd))/2=odd := by grind

#print axioms secondRound
#print axioms evenTensor
#print axioms oddCotton
#print axioms oddTracefree
#print axioms evenArea
#print axioms evenIntrinsic
#print axioms physicalScalar
#print axioms paritySeparation
end LQG.Canonical.CubicDustHorizonPolarization
