import Std

/-! # Proper residence in a finite original volume detector
The normalized two WDW waves give a direct 1/n and an interference 1/n
in actual tape occupation.  At the cutoff the reflected term sees a
one-sided, not sign-independent, shallow-mode response.  This file
checks the literal two-quadrature wave, normalized soft complex ratio
and real integral numerator that produces the one-sided result.
Continuum trace and uniform moving-cutoff limits: tr-volume-sojourn.md. -/
namespace LQG.Phenomenology.TRProperSojourn
open Lean.Grind Std
variable {R:Type} [Field R]

/-- A=e^(i phase) has components a,b; exp(i kL) has c,s. Twice its
real part (up to the site normalization) contributes the actual free
term and the complex reflection A², not the modulus |A|². -/
theorem two_rays (a b c s:R) (ac:a^2+b^2=1) (cs:c^2+s^2=1) :
    2*(a*c+b*s)^2 = 1+(a^2-b^2)*(c^2-s^2)+4*a*b*c*s := by grind

/-- For z=κ log M and v=k log M the bright vertical reflection is 1.
The true shifted low-band reflection is (v−iz)/(v+iz), NOT an
even-in-κ Breit–Wigner *intensity*.  Its norm is one, but its changing
phase controls the real dwell cutoff experiment. -/
theorem soft_reflection (z v X Y:R) (nv:z^2+v^2≠0)
    (first:(z^2+v^2)*X=v^2-z^2) (second:(z^2+v^2)*Y= -2*z*v) :
    X^2+Y^2=1 ∧ (z^2+v^2)*(X-1)= -2*z^2 := by constructor <;> grind

/-- sin(2v),cos(2v) quadratures of 1−exp(−2iv). Clearing the actual
Fourier integral in v leaves a signed pair of *different* real
Poisson integrals, which cancel for negative z only. -/
theorem cutoff_numerator (z v X Y a b T:R)
    (first:(z^2+v^2)*X=v^2-z^2) (second:(z^2+v^2)*Y= -2*z*v)
    (measured:v*T=(X-1)*b+Y*(1-a)) :
    v*(z^2+v^2)*T= -2*z*(z*b+v*(1-a)) := by grind

/-- After the standard half-line cosine integral one obtains
−π z(1/|z|+1/z)(1−exp(−2|z|)). Verify both branches before
using the number of states entering the physical volume window. -/
theorem onset (z t pref decay a b:R) (nz:z≠0) (nt:t≠0)
    (cosMoment:2*t*a=pref*(1-decay)) (sinMoment:2*z^2*b=pref*(1-decay)) :
    (z=t → -2*z*(z*b+a)= -2*pref*(1-decay)) ∧
    (z= -t → -2*z*(z*b+a)=0) := by constructor <;> intro h <;> grind

/-- Sharp-cut finite cutoffs of a resolved normalized newborn bound
profile have complementary missing mass, rather than a discontinuous
integer subtraction at every M. The limiting conditional cumulative
probability is obtained analytically in tr-volume-sojourn.md. -/
theorem missed_mass (decay pref edge excess:R) (free:edge=pref*decay)
    (shift:excess= -2*pref+2*edge) : excess= -2*pref*(1-decay) := by grind

end LQG.Phenomenology.TRProperSojourn
#print axioms LQG.Phenomenology.TRProperSojourn.two_rays
#print axioms LQG.Phenomenology.TRProperSojourn.soft_reflection
#print axioms LQG.Phenomenology.TRProperSojourn.cutoff_numerator
#print axioms LQG.Phenomenology.TRProperSojourn.onset
