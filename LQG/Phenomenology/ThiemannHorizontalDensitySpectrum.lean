import Std

/-! # Möbius uniformization of the original horizontal density
The true horizontal positive states are Dirichlet functions on a slit
half-plane which extend across that slit. The spectral reduction is in
tr-horizontal-exact-spectrum.md. These are its actual disk conjugation,
original low row, both full Jacobi recursions, and half-shift Weyl arithmetic.
All statements are exact over any characteristic-zero scalar field. -/
namespace LQG.Phenomenology.TRHorizontalDensitySpectrum
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- Squaring the disk radical after w=(1+z)/(1-z) gives the
  slit endpoint g=γ² rather than its reciprocal. -/
theorem source_radical (z w ξ A g:R)
    (h:(1-z)*w=1+z) (p:A=1+g) (q:A*ξ=g-1) :
    A*(1-2*ξ*z+z^2)=(1-z)^2*(w^2+g) := by grind

/-- The conjugated two-sheet multiplier, with s²=w²+g, L²=1+g
and ζ=(s−L)/(s+L), is exactly (ζ⁻¹−ζ)/(2A). Cleared form
extends over the removable products at z=ζ=0. -/
theorem slit_multiplier (T s L y:R)
    (hs:s+L≠0) (hL:L≠0)
    (hy:(s+L)*y=s-L) (ht:T*L*(s^2-L^2)=2*s) :
    2*L^2*T*y=1-y^2 := by
  have h1:(s+L)^2*(1-y^2)=4*s*L := by grind
  have h2:(s+L)^2*y=s^2-L^2 := by grind
  grind

/-- The derivative of the actual slit coordinate at z=0 is 1/A.
Consequently the normalized projection of the original |v|=4 tape
is exactly the first slit-coordinate mode, with success 1/A². -/
theorem first_jet (L s₁ y₁:R) (hL:L≠0)
    (ds: 2*L*s₁=4) (dy:2*L*y₁=s₁) : L^2*y₁=1 := by grind

/-- Raw Euler-coefficient contraction for EVERY n>=1 including the
first row: derivative norm kills the constant shift. This is 2*X:
X=1−2 A D, with D the full signed current (4ρ/ρc). -/
theorem two_step_row (n left center right:R) :
    2*n*center-((n-1)*(center-left)-(n+1)*(right-center)) =
      (n-1)*left+(n+1)*right := by grind

/-- Separating n=2(j+c)+1 gives Legendre indices c=0 and c=1/2.
This is the unnormalized recurrence after the square-root tape
basis factors have been canceled, not an asymptotic coefficient. -/
theorem shifted_legendre (n j c prev here next x:R)
    (index:n=2*(j+c)+1)
    (row: 2*n*x*here=(n-1)*prev+(n+1)*next) :
    (2*(j+c)+1)*x*here=(j+c)*prev+(j+c+1)*next := by grind

/-- Norm-complement identity for the bottom and top spectral bounds.
A zero form at either endpoint forces the corresponding multiplier
times the input to be constant; the inverse has non-Hardy poles. -/
theorem both_endpoint_norms (n low high:R) :
    n*((high-low)^2+(high+low)^2)=2*n*(high^2+low^2) := by grind

/-- Two Weyl solutions: odd uniform Legendre chain, and even chain
with boundary resolvent 4 Q_{1/2}/Q_{-1/2}. This includes the
boundary term of the half-line (not the full-line Legendre ratio). -/
theorem half_weyl (x prev here next m:R)
    (nonzero:prev≠0) (bc:m*(4*x*here-3*next)=4*here)
    (legendre:4*x*here=prev+3*next): m*prev=4*here := by grind

/-- Stieltjes cut of that *actual* half-order ratio. For b=π/2
and P_c Q_{c−1}−P_{c−1}Q_c=2, this is the numerator +4 of the
normalized even-channel density in the variable x∈(−1,1). -/
theorem half_cut (p q u v b:R) (wr:p*v-u*q=2):
    4*(b*p*v-b*u*q)=8*b := by grind
end LQG.Phenomenology.TRHorizontalDensitySpectrum
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.source_radical
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.slit_multiplier
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.first_jet
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.two_step_row
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.shifted_legendre
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.both_endpoint_norms
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.half_weyl
#print axioms LQG.Phenomenology.TRHorizontalDensitySpectrum.half_cut
