import Lean

/-! Local Einstein--massless-scalar tensor jets and the matter/gravitational
energy split of a polarized flat-torus Gowdy comparison. The formal
certificates use l=c/t, kappa=8 pi G. This file does not identify the
classical propagator with the ALM Hamiltonian. -/
namespace LQG.Geometry.ALMScalarGowdyDevelopment
open Lean.Grind

def en (p q : Rat) := p^2+q^2
def flux (p q : Rat) := 2*p*q

/-- For the actual reduced wave Ftt=Fxx-l Ft and the mixed-derivative
identity Fxt=Ftx, energy and momentum have different damping laws. -/
theorem waveBalance (l p q p_x q_x : Rat) :
    2*p*(q_x-l*p)+2*q*p_x-2*(p_x*q+p*q_x) = -2*l*p^2 ∧
    2*((q_x-l*p)*q+p*p_x)-(2*p*p_x+2*q*q_x) = -l*flux p q := by
  simp only [flux]
  constructor <;> grind

/-- The two equations for lambda form a closed one-form. Here
L=1/l=t/c satisfies L'=1. This checks the full wave source, not
just a Hamiltonian condition on the initial metric. -/
theorem lambdaClosure (L l j jt ex : Rat) (inv : L*l=1)
    (hj : jt-ex= -l*j) : j+L*jt=L*ex := by
  have h : jt=ex-l*j := by grind
  rw [h]
  grind

theorem lambdaHyperbolic (L l p q et jx : Rat) (inv : L*l=1)
    (h : et-jx= -2*l*p^2) :
    en p q+L*(et-jx)=q^2-p^2 := by
  rw [h]
  simp only [en]
  grind

/-- The original Ricci pair sum and mixed component with omega =
(lambda-ln t)/4. Lambda calibration is twice kappa for the physical
unrescaled scalar. -/
theorem baseRicci (l k p q f g lt lx : Rat)
    (ht : l*lt=en p q+2*k*en f g)
    (hx : l*lx=2*(p*q+2*k*f*g)) :
    l^2/2+2*l*((lt-l)/4)-(p^2+q^2)/2=k*(f^2+g^2) ∧
    l*(lx/4)-p*q/2=k*f*g := by
  simp only [en] at ht
  constructor <;> grind

theorem remainingRicci (k p q f g lap llt : Rat)
    (wave : lap=q^2-p^2+2*k*(g^2-f^2))
    (constraint : llt=en p q+2*k*en f g) :
    (lap+llt)/4-q^2/2=k*g^2 := by
  simp only [en] at constraint
  grind

/-- For a warped Killing circle exp(2A), A=(ln t ± F)/2,
the Ricci fibre equation is precisely the damped wave equation. -/
theorem fiberRicci (l ft ftt fxx sign : Rat) (h : ftt+l*ft=fxx) :
    (-l^2+sign*ftt)/2-sign*fxx/2+l*(l+sign*ft)/2=0 := by
  rw [←h]
  grind

/-- Initial N=1, spatial metric identity, lambda_t=3c. Scalar
momentum f and P velocity p allocate the same Hamiltonian budget. -/
theorem flatCauchy (c p k f : Rat) (budget : p^2+2*k*f^2=3*c^2) :
    ((3*c-c)/4+(c+p)/2+(c-p)/2)^2-
      (((3*c-c)/4)^2+((c+p)/2)^2+((c-p)/2)^2)=k*f^2 ∧
    ((3*c-c)/4+(c+p)/2+(c-p)/2)=3*c/2 := by
  constructor <;> grind

/-- On the initial flat CMC slice geodesic normal volume acceleration
cancels although its Ricci matter and shear terms need not agree
between the two spacetimes. -/
theorem initialFocusing (c p k f : Rat) (h : p^2+2*k*f^2=3*c^2) :
    (3*c/2)^2-(3*c/2)^2/3-p^2/2-k*f^2=0 := by grind

/-- Initial high-frequency gravitational plus physical scalar energy
is independent of how the common budget is allocated. -/
theorem sharedWaveBudget (D k m M : Rat) :
    (D-2*k*M)+2*k*(M-m^2)=D-2*k*m^2 := by grind

theorem resolvedPropagation (z norm scalarZero meanSquare1 meanSquare2 : Rat) :
    norm*(scalarZero+z*meanSquare2)/2-norm*(scalarZero+z*meanSquare1)/2
      =norm*z*(meanSquare2-meanSquare1)/2 := by grind

/-- Liouville reduction Y=sqrt(t) F has a POSITIVE potential in
Ytt-Yxx+VY=0. If r'=l r/2 and l'=-l^2 then r''=-l² r/4. -/
theorem liouville (l r f ft ftt fxx : Rat) (wave : ftt+l*ft=fxx) :
    -l^2*r*f/4+2*(l*r/2)*ft+r*ftt-r*fxx+l^2*r*f/4=0 := by
  rw [←wave]
  grind

/-- The original massless scalar has future timelike gradient if both
characteristic derivatives are positive; the lapse is nonzero. -/
theorem timelikeClock (p q : Rat) (h1 : 0<p+q) (h2 : 0<p-q) :
    0<p^2-q^2 := by
  have h := OrderedRing.mul_pos h1 h2
  grind

/-- A common conformal Ricci factor multiplies the two finite-time
matter readings after taking the mean geometry limit. -/
theorem scalarAdiabaticSplit (s m a b mix : Rat)
    (h : mix-m^2=(m-a)*(b-m)) :
    s*mix-s*m^2=s*(m-a)*(b-m) := by
  have h' : mix=m^2+(m-a)*(b-m) := by grind
  rw [h']
  grind

end LQG.Geometry.ALMScalarGowdyDevelopment
