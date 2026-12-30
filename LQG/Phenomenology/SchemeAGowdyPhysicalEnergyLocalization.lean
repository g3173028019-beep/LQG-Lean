import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyPhysicalEnergyLocalization

/-! Exact finite identities underlying the global weighted original hybrid
Fock-energy graph estimate and its large-volume physical spectral sharpness.
The unbounded operators, direct integral and spectral localization are in
the analytic companion note. -/

section Field
variable {R : Type} [Field R]

/-- The two hopping phases have the exact eikonal decomposition even
when their weights or adjacent phase increments differ. -/
theorem eikonal_real_residual (a b E x xprev : R)
    (shell : (a+b)*x+E=0) :
    a*x+b*xprev+E=b*(xprev-x) := by grind

theorem eikonal_imaginary_residual (a b y yprev : R) :
    a*y-b*yprev=(a-b)*y+b*(y-yprev) := by grind

/-- Real/imaginary residual decomposition with nonconstant envelope. -/
theorem envelope_real_residual
    (a b E x xp f fp fm : R) (shell : (a+b)*x+E=0) :
    a*x*fp+b*xp*fm+E*f =
      a*x*(fp-f)+b*xp*(fm-f)+b*(xp-x)*f := by grind

theorem envelope_imaginary_residual
    (a b y yp f fp fm : R) :
    a*y*fp-b*yp*fm=
      a*y*(fp-f)-b*yp*(fm-f)+
      ((a-b)*y+b*(y-yp))*f := by grind

/-- A cube-root volume unit precisely balances the source's
two-thirds free coefficient and linear hopping. -/
theorem graph_scale (r A a : R) (ha : A=r^2) (hb : a=r^3) :
    r*A=a := by grind

theorem interaction_scale (r ri A B : R)
    (hr : r*ri=1) (ha : A=r^2) (hb : B=ri^2) :
    B = A*ri^4 := by grind

theorem physical_frequency (gamma energy freq : R)
    (h : freq^2=-(2*gamma^2*energy)) :
    energy+freq^2/(2*gamma^2)=0 ∨ 2*gamma^2=0 := by
  by_cases hn : 2*gamma^2=0
  · exact Or.inr hn
  · left
    have ha := Field.mul_inv_cancel hn
    grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Spectral probability bound once the complement has a gap. The
variables are the squared residual and the probabilities, not energies. -/
theorem spectral_mass_bound (gap residual prob : R)
    (hg : 0<gap) (h : gap*prob≤residual) :
    gap*(1-prob)≥gap-residual := by grind

/-- Removing a relative small term in the fibre graph estimate is
legitimate without commuting H0 and Hint. -/
theorem absorb_relative_bound (a b h0 err : R)
    (h : a*h0≤err+b*h0) :
    (a-b)*h0≤err := by grind

end Ordered

#print axioms eikonal_real_residual
#print axioms envelope_real_residual
#print axioms interaction_scale
#print axioms physical_frequency
#print axioms spectral_mass_bound
end LQG.Phenomenology.SchemeAGowdyPhysicalEnergyLocalization
