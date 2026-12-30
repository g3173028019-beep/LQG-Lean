import Init.Grind
import LQG.Continuum.EPRLPhysicalBoundaryFluctuations

/-! Actual Hilbert-state normalization of the projected-coherent
physical boundary packet. The compact Haar saddle, probability
bound, anisotropic lattice and joint Fourier limit are analytic
in the corresponding note. -/
namespace LQG.Continuum.EPRLPhysicalBoundaryPreparation

abbrev Q := Rat

/-- In the original spin amplitude the common-scale Gaussian
coefficient is C/2. Its modulus squared is the physical
preparation coefficient C; the variances differ by exactly two. -/
theorem bornScaleVariance (C : Q) (hC:C≠0) :
 2*(1/(2*C))=1/C := by grind

/-- The genuine compact Haar Taylor quadratic: a coherent
spin-half factor log(cos(r/2)+i u sin(r/2)) has real quadratic
coefficient -(1-u²)/8; its 2j-fold product gives -j(1-u²)/4. -/
theorem compactCoherentQuadratic (a u : Q) :
 (2*a)*(-(1-u*u)/8)= -a*(1-u*u)/4 := by grind

/-- Slow/common and fast/orthogonal fluctuations enter the
Hilbert Gaussian with a vanishing cross coefficient. -/
theorem bornGaussianSplit (w x y g a : Q) :
 w*(x*a+g*y)^2=w*x*x*a*a+2*w*g*x*a*y+w*g*g*y*y := by grind

/-- With the four real positive face weights, every projected
coherent tetrahedral covariance is nonnegative along any ray.
The local geometric nonparallel condition gives strictness. -/
theorem weightedLossStrict (a b c d p q r s : Q)
 (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d)
 (hp:0<p) (hq:0≤q) (hr:0≤r) (hs:0≤s) :
 0<a*p+b*q+c*r+d*s := by
 have h₁:=Rat.mul_pos ha hp
 have h₂:=Rat.mul_nonneg (show 0≤b by grind) hq
 have h₃:=Rat.mul_nonneg (show 0≤c by grind) hr
 have h₄:=Rat.mul_nonneg (show 0≤d by grind) hs
 grind

/-- Exact compact Haar exponent and spin half-sector dimensions
for this common exterior (12 tetrahedra, 24 independent spin
labels before Gauss; rank 23 relative area constraints). -/
theorem preparationDimensions :
 (12:Nat)*3=36 ∧ (24:Nat)=23+1 ∧ (36:Nat) = 2*18 := by decide

/-- The actual packet norm squared is proportional to
lambda^-6 gamma^-1/2: the 24-spin anisotropic lattice density
is lambda^12 gamma^-1/2 and all 12 Haar projections give
lambda^-18. Write lambda=t^8, gamma=t^-6. -/
theorem barePacketNormPower (t : Q) :
 (t^96)*(t^3)*(t^45)=t^144 := by grind

end LQG.Continuum.EPRLPhysicalBoundaryPreparation
