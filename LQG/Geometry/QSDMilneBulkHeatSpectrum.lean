import Lean

/-!
Finite certificates for reconstructing the scalar spatial heat trace on a
compact Milne slice from actual face fluxes and volume in the original
common QSD/Master point state. The continuum heat kernel, inverses on
coherent states and mesh estimates are proved separately in the note.
-/
namespace LQG.Geometry.QSDMilneBulkHeatSpectrum
open Lean.Grind

structure Vec (R : Type) where
  x : R
  y : R
  z : R
deriving Repr

def dot {R : Type} [CommRing R] (a b : Vec R) : R :=
  a.x*b.x+a.y*b.y+a.z*b.z

def cross {R : Type} [CommRing R] (a b : Vec R) : Vec R :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

def det {R : Type} [CommRing R] (a b c : Vec R) : R := dot a (cross b c)

theorem cofFirst {R : Type} [CommRing R] (a b c : Vec R) :
    dot a (cross b c)=det a b c ∧
    dot a (cross c a)=0 ∧ dot a (cross a b)=0 := by
  simp only [det, dot, cross]
  exact ⟨True.intro, by grind, by grind⟩

theorem detCycle {R : Type} [CommRing R] (a b c : Vec R) :
    det b c a=det a b c ∧ det c a b=det a b c := by
  simp only [det, dot, cross]
  constructor <;> grind

def lin {R : Type} [CommRing R] (u v w : R) (a b c : Vec R) : Vec R :=
  ⟨u*a.x+v*b.x+w*c.x,u*a.y+v*b.y+w*c.y,u*a.z+v*b.z+w*c.z⟩

theorem dotLin {R : Type} [CommRing R] (x a b c : Vec R) (u v w : R) :
    dot x (lin u v w a b c)=u*dot x a+v*dot x b+w*dot x c := by
  simp only [dot, lin]; grind

/-- Twice the outgoing face-area vector weighted by its opposite nodal
value, for an oriented tetra with three edge columns a,b,c from node 0. -/
def twoFlux {R : Type} [CommRing R] (a b c : Vec R) (f₀ f₁ f₂ f₃ : R) :
    Vec R := lin (f₀-f₁) (f₀-f₂) (f₀-f₃) (cross b c) (cross c a) (cross a b)

theorem constantClosure {R : Type} [CommRing R] (a b c : Vec R) (s : R) :
    twoFlux a b c s s s s = ⟨0,0,0⟩ := by
  simp only [twoFlux, lin]
  congr 1 <;> grind

/-- Pairing the flux sum with the three real edges recovers all
barycentric scalar-field differences times the oriented determinant. -/
theorem fluxEdgeRecovery {R : Type} [CommRing R] (a b c : Vec R) (f₀ f₁ f₂ f₃ : R) :
    let x:=twoFlux a b c f₀ f₁ f₂ f₃
    dot a x=det a b c*(f₀-f₁) ∧
    dot b x=det a b c*(f₀-f₂) ∧ dot c x=det a b c*(f₀-f₃) := by
  simp only [twoFlux, dotLin]
  obtain ⟨ha,haa,hab⟩:=cofFirst a b c
  obtain ⟨hb,hbb,hbc⟩:=cofFirst b c a
  obtain ⟨hc,hcc,hca⟩:=cofFirst c a b
  obtain ⟨_,_⟩:=detCycle a b c
  exact ⟨by grind,by grind,by grind⟩

def mass20 {R : Type} [CommRing R] (f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : R) : R :=
  (f₀+f₁+f₂+f₃)*(g₀+g₁+g₂+g₃)+f₀*g₀+f₁*g₁+f₂*g₂+f₃*g₃

theorem masses {R : Type} [CommRing R] (a b c d : R) :
    mass20 (1:R) 1 1 1 1 1 1 1 = 20 ∧
    mass20 (1:R) 1 1 1 a b c d = 5*(a+b+c+d) ∧
    mass20 a b c d a b c d=(a+b+c+d)^2+a^2+b^2+c^2+d^2 := by
  simp only [mass20]
  exact ⟨by grind,by grind,by grind⟩

/-- With sectional curvature minus one in dimension three, the radial
H3 heat kernel is A(r) times the Euclidean radial one times exp(-t).
Multiply the two needed differential identities by sinh(r)^3, or by
r*sinh(r)^2. Here s=sinh(r), c=cosh(r), c^2-s^2=1. The squared-looking
symbols below stand for numerator polynomials of A=r/s and its derivatives. -/
theorem radialHeatConjugation {R : Type} [CommRing R] (r s c : R)
    (_hyp : c^2-s^2=1) :
    (-2*c*s-r*s^2+2*r*c^2)+2*c*(s-r*c) = -r*s^2 ∧
    2*r*(s-r*c)+2*r^2*c=2*r*s ∧ c^2-s^2=1 := by
  exact ⟨by grind,by grind,_hyp⟩

/-- Source of the heat-trace window: eigenvalue error is O(ε+h²+
h² λ), hence each time-damped mode costs a term with λ or λ². -/
theorem scaledHeatMode {R : Type} [CommRing R] (t lam eps h : R) :
    t*lam*(eps+h^2*(1+lam)) =
      (eps+h^2)*(t*lam) + h^2*t*lam^2 := by grind

/-- For t²=h the dimensionless curvature estimator's leading error
h²/t² is exactly h, not an O(1) fixed-mesh UV contribution. -/
theorem curvatureWindow {R : Type} [CommRing R] (t h : R) (hscale : t^2=h) :
    h^2=t^2*h ∧ h^2*t=t^3*h := by grind

end LQG.Geometry.QSDMilneBulkHeatSpectrum
