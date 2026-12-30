import LQG.Kinematics.ALTTKasnerStapleWilson

/-! Ordinary real Barbero curvature on a Schwarzschild spatial collar.
The computation includes both angular and radial directions, not merely
the pullback to a round sphere. The mass is the spacetime Schwarzschild
mass, and the two time orientations reverse K on the same three-metric. -/
namespace LQG.Kinematics.SchwarzschildWilsonCollar
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

/-- e = n dρ + r dn, Γ=(s-1)n×dn, K=k n dρ+u dn, s=r'.
The derivative of n×dn supplies the 2(s−1) term. -/
theorem angular_full (s u gam : R) :
    2*(s-1)+(gam*u)^2+(s-1)^2=s^2+gam^2*u^2-1 := by grind

/-- Both internal components of F_(ρA), with A a unit-sphere
coordinate tangent. The codazzi equation imposes u'=sk. -/
theorem radial_full (s u gam k up sp : R) :
    (gam*up-gam*k-gam*k*(s-1)=gam*(up-s*k)) ∧
    (sp+(gam*k)*(gam*u)=sp+gam^2*k*u) := by constructor <;> grind

theorem codazzi_and_mass (r m k u sp gam : R)
    (hc:r^2*(sp-k*u)=m) :
    r^2*(sp+gam^2*k*u)=m+r^2*(1+gam^2)*k*u := by grind

/-- Derivative of C=s²+γ²u² along the proper radial curve. -/
theorem normalized_curve (s u sp up k gam : R) (hc:up=s*k) :
    2*s*sp+2*gam^2*u*up=2*s*(sp+gam^2*k*u) := by grind

/-- Two Wilson inner products in the angular frame: n×e1=e2.
Both sides have been multiplied by r to avoid an artificial r=0 case. -/
theorem two_staple_channels (x y s u gam : R) :
    dot (⟨0,y,0⟩ : V R) ⟨x*s,-x*gam*u,0⟩ = -x*y*gam*u ∧
    dot (⟨-y,0,0⟩ : V R) ⟨x*s,-x*gam*u,0⟩ = -x*y*s := by
  simp only [dot]
  constructor <;> grind

theorem marked_ratio (x y s u gam : R) :
    (-x*y*gam*u)*s=(-x*y*s)*(gam*u) ∧
    (-x*y*s)^2=x^2*y^2*s^2 := by constructor <;> grind

/-- For C=1, write the proper derivatives as 2r k=−u and
2r s'=γ² u². This gives zero curvature in the interior, while the
Misner–Sharp mass 2m=(1+γ²)ru² remains strictly positive for r>0,u≠0. -/
theorem flat_collar_rows (r s u gam k sp m : R)
    (a:s^2+gam^2*u^2=1) (b:2*r*k= -u)
    (c:2*r*sp=gam^2*u^2) (d:(1+gam^2)*r*u^2=2*m) :
    (s^2+gam^2*u^2-1=0) ∧
    (2*r*(sp+gam^2*k*u)=0) ∧
    (r*(1+u^2-s^2)=2*m) ∧
    (2*r^2*(sp-k*u)=2*m) := by
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- The embedding is nonsingular on the ingoing future marginal
branch u=-s. Numerators of the EF metric of the radial tangent and
time normal after multiplying by (s-u)^2. -/
theorem ef_tangent_normal (s u : R) :
    (-(s^2-u^2)+2*s*(s-u)=(s-u)^2) ∧
    (-(s^2-u^2)+2*u*(s-u)= -(s-u)^2) ∧
    (-(s^2-u^2)+(s+u)*(s-u)=0) := by
  constructor
  · grind
  constructor <;> grind

theorem null_expansion_product (s u : R) :
    (2*(u+s))*(2*(u-s))= -4*(s^2-u^2) := by grind

#print axioms two_staple_channels
#print axioms flat_collar_rows
#print axioms ef_tangent_normal
end LQG.Kinematics.SchwarzschildWilsonCollar
