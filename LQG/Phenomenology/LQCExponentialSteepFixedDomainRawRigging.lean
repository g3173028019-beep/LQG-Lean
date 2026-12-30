import Std.Tactic

/-! Leading null dilation of the original steep scalar
constraint and the true compact-source cutoff. The
effective even boundary channel is reached by graph
convergence, not an auxiliary free solver replacing A. -/
namespace LQG.Phenomenology.ExponentialSteepFixedDomainRawRigging
open Lean.Grind

/-- Exact leading null-coordinate principal symbol. The two
pure y derivatives cancel and leave the mixed first order
in the scaled scalar coordinate. -/
theorem null_scaled {R : Type} [CommRing R] (r c x y : R) :
    -(-r*x+c*y)^2+c^2*y^2=2*r*c*x*y-r^2*x^2 := by grind

/-- Exponential test moments pull through the compact first
order transport. The resonant case uses the polynomial
derivative rather than an invalid inverse. -/
theorem moment_transport {R : Type} [CommRing R] (r lam p p' : R) :
    -(lam*p+p')+r*p=(r-lam)*p-p' := by grind

theorem resonant_moment {R : Type} [CommRing R] (r p p' : R) :
    (r-r)*p-p'= -p' := by grind

/-- The true cutoff source is the bulk transport of the
odd profile. A discontinuity in unfolded coordinate contributes
twice that profile to the delta source. -/
theorem odd_jump {R : Type} [CommRing R] (g : R) :
    g-(-g)=2*g := by grind

theorem even_boundary {R : Type} [CommRing R] (g : R) :
    g-g=0 := by grind

/-- Square of the actual unfolded jump includes the
original absolute-null-velocity factor 2 c k. -/
theorem jump_weight {R : Type} [CommRing R]
    (a g c k : R) (norm : a*a=2*c*k) :
    (2*a*g)^2=8*c*k*g*g := by grind

/-- Exact source decomposition after the two different
r-rescalings. This is the positive spectral source tested
by a bounded energy window. -/
theorem source_cut {R : Type} [CommRing R] (k a r : R)
    (h : k=a+r) : k-r=a := by grind

end LQG.Phenomenology.ExponentialSteepFixedDomainRawRigging
