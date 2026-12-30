import Std.Tactic

/-! Real finite identities behind the rare low-density geometric
measurement and its macroscopic volume disturbance. The derivative
Wronskian proves the signed diagonal/off-diagonal Hankel kernel;
the radial mass and rare-success normalization use different
powers of the incident volume. -/
namespace LQG.Phenomenology.ExponentialHardEdgePostselectedVolume
open Lean.Grind

/-- Bessel equations in divergence form for f=J₀(ru), g=J₀(u). -/
theorem radial_wronskian {A : Type} [CommRing A]
    (r u f df ddf g dg ddg : A)
    (one : u*ddf+df= -(r*r*u*f))
    (two : u*ddg+dg= -(u*g)) :
    (df*g-f*dg)+u*(ddf*g+df*dg-df*dg-f*ddg)
      = (1-r^2)*u*f*g := by grind

/-- Boundary primitive for cumulative success at r=1. -/
theorem radial_diagonal {A : Type} [CommRing A]
    (u a b da db : A) (h₀ : da= -b) (h₁ : u*db=u*a-b) :
    2*u*(a^2+b^2)+u^2*(2*a*da+2*b*db)=2*u*a^2 := by grind

/-- When the filter boundary hits a zero, the slower outgoing
endpoint term cancels exactly; the derivative term need not. -/
theorem edge_dark {A : Type} [CommRing A] (z r jr djr j dj : A)
    (zero : j=0) :
    z*(r*djr*j-jr*dj)= -(z*jr*dj) := by grind

/-- n amplitudes scale by 1/n, not 1/√n. Dividing by the
probability C/n leaves one factor of 1/n in a cell. -/
theorem rare_cell (n z c q : Rat) (h : n*q=c) :
    (n*z)^2*q=n*c*z^2 := by grind

end LQG.Phenomenology.ExponentialHardEdgePostselectedVolume
