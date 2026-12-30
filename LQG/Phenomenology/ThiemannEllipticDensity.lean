import Std

/-! # Exact original kinematic density, not an effective Fourier multiplier
The midpoint n+r/2 is exactly the product-rule coefficient needed to
reduce the genuine five-site resolvent to a first-order ODE on the
generating disk.  One boundary constant survives at n=0; there is no
second spurious forcing at n=-1. The scalar elliptic periods, limiting
absorption, radial Yukawa inverse volume and pure-a.c. conclusions are
analytic in tr-elliptic-kinematic-density.md. -/
namespace LQG.Phenomenology.TREllipticDensity
open Lean.Grind Std
variable {R:Type} [Field R]
attribute [local instance] Ring.intCast Semiring.natCast

/-- Coefficients ordered from powers zero to four, without assuming
positive n; the recurrence is the *actual* 4n-tape recurrence. -/
def conv (a b c:R) (f:Int→R) (m:Int) : R :=
  a*f m + b*f (m-1) + c*f (m-2) + b*f (m-3) + a*f (m-4)

def eulerSymbol (a b c:R) (f:Int→R) (m:Int) : R :=
  b*f (m-1)+2*c*f (m-2)+3*b*f (m-3)+4*a*f (m-4)

def ode (a b c:R) (f:Int→R) (m:Int) : R :=
  2*conv a b c (fun j => (j:R)*f j) m + eulerSymbol a b c f m -2*conv a b c f m

def tape (a b c:R) (f:Int→R) (n:Int) : R :=
  a*((2*(n:R)+2)*f (n+2)+(2*(n:R)-2)*f (n-2))+
  b*((2*(n:R)+1)*f (n+1)+(2*(n:R)-1)*f (n-1))+2*c*(n:R)*f n

/-- 2Q zH' +(zQ'−2Q)H at power n+2 = true doubled (D−λ) row
in h_n=f_n/√n. No large-n limit enters. -/
theorem original_row (a b c:R) (f:Int→R) (n:Int) :
    ode a b c f (n+2)=tape a b c f n := by
  simp only [ode,conv,eulerSymbol,tape]
  rw [show n+2-1=n+1 by omega,show n+2-2=n by omega,
      show n+2-3=n-1 by omega,show n+2-4=n-2 by omega]
  push_cast; grind

/-- The pole of the symbol creates *one* common constant, not two
independent ghost volume amplitudes. -/
theorem original_boundary (a b c:R) (f:Int→R) (support:∀j, j≤0 → f j=0) :
    tape a b c f 0 = 2*a*f 2+b*f 1 ∧ ∀n:Int,n<0 → tape a b c f n=0 := by
  constructor
  · simp [tape,support]
    <;> grind
  · intro n neg
    by_cases low:n= -1
    · subst n; simp [tape,support] <;> grind
    · have h1:=support (n+2) (by omega)
      have h2:=support (n+1) (by omega)
      have h3:=support n (by omega)
      have h4:=support (n-1) (by omega)
      have h5:=support (n-2) (by omega)
      simp [tape,h1,h2,h3,h4,h5] <;> grind

/-- Both reciprocal root pairs of the true quartic, with the source
coefficients g=γ², not free choices fitted to a spectral interval. -/
theorem quartic (g E v w z:R) (sum:(1+g)*(v+w)=2*g)
    (product:(1+g)*v*w=g-1+E) :
    -(1+g)*(z^2-2*v*z+1)*(z^2-2*w*z+1)=
    -(1+g)*(1+z^4)+4*g*(z+z^3)+(2-6*g-4*E)*z^2 := by grind

/-- The radial image of a true Laguerre tape row is X exp(−X/2)L.
These are its literal second derivative components, after dividing out
the exponential. The original Laguerre ODE then yields N f=n f. -/
theorem radial_volume (X n L L₁ L₂ f₂:R) (odeL:X*L₂+(2-X)*L₁+(n-1)*L=0)
    (der:4*f₂=(X-4)*L+4*(2-X)*L₁+4*X*L₂) :
    -(4*X)*f₂+X*(X*L)=4*n*(X*L) := by grind

end LQG.Phenomenology.TREllipticDensity
#print axioms LQG.Phenomenology.TREllipticDensity.original_row
#print axioms LQG.Phenomenology.TREllipticDensity.original_boundary
#print axioms LQG.Phenomenology.TREllipticDensity.quartic
#print axioms LQG.Phenomenology.TREllipticDensity.radial_volume
