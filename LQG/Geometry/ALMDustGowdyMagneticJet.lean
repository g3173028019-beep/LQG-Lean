import Lean

/-! Finite algebra of the inhomogeneous polarized-vacuum Cauchy benchmark.
The quantum state estimates and continuum limits are proved in the companion
note. The algebra here uses the real orientation [J1,J2]=J3, plus extrinsic
convention dot(g)=2K, and plane order yz,zx,xy. -/
namespace LQG.Geometry.ALMDustGowdyMagneticJet
open Lean.Grind

abbrev V := Rat × Rat × Rat

def ex : V := (1,0,0)
def ey : V := (0,1,0)
def ez : V := (0,0,1)

def scale (a : Rat) (v : V) : V := (a*v.1,a*v.2.1,a*v.2.2)
def add (u v : V) : V := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def cross (v w : V) : V :=
  (v.2.1*w.2.2-v.2.2*w.2.1,v.2.2*w.1-v.1*w.2.2,v.1*w.2.1-v.2.1*w.1)

def x (f : Rat) := 1/2+f
def y (f : Rat) := 1/2-f
def z (f : Rat) := f^2-1/4

theorem vacuumBalance (f : Rat) :
    x f+y f=1 ∧ z f= -(x f*y f) ∧
    (x f+y f+z f)^2-((x f)^2+(y f)^2+(z f)^2)=0 := by
  simp only [x,y,z]
  constructor
  · grind
  constructor <;> grind

/-- Actual momentum divergence along z is a finite difference of the
transverse trace; no slow-variation assumption is required for its vanishing. -/
theorem momentumDifference (a b : Rat) :
    (z b-(x b+y b+z b))-(z a-(x a+y a+z a))=0 := by
  simp only [x,y,z]
  grind

/-- Integrability of the two areal-Gowdy lapse quadratures for one
genuine Fourier mode. U,V,W represent Y,Y',Y'', respectively. -/
theorem gowdyQuadrature (t omega s c u v w : Rat) (ode : t*w+v+t*omega^2*u=0) :
    2*t*omega*(v^2-omega^2*u^2)*s*c =
      2*omega*(v*u+t*v^2+t*u*w)*s*c := by
  have h : 2*t*omega*(v^2-omega^2*u^2)*s*c -
      2*omega*(v*u+t*v^2+t*u*w)*s*c =
      (-2*omega*u*s*c)*(t*w+v+t*omega^2*u) := by grind
  rw [ode] at h
  grind

/-- SO(3) curvatures of the actual small loops to order h²: the axial
parts are connection commutators; the transverse parts probe dK. -/
theorem curvatureYZ (b f fp : Rat) :
    add (scale (b*fp) ey) (cross (scale (b*y f) ey) (scale (b*z f) ez)) =
      (b^2*y f*z f,b*fp,0) := by
  simp only [scale,ey,ez,cross,add]
  apply Prod.ext
  · grind
  apply Prod.ext <;> grind

theorem curvatureZX (b f fp : Rat) :
    add (scale (b*fp) ex) (cross (scale (b*z f) ez) (scale (b*x f) ex)) =
      (b*fp,b^2*z f*x f,0) := by
  simp only [scale,ex,ez,cross,add]
  apply Prod.ext
  · grind
  apply Prod.ext <;> grind

theorem curvatureXY (b f : Rat) :
    cross (scale (b*x f) ex) (scale (b*y f) ey) = (0,0,b^2*x f*y f) := by
  simp only [scale,ex,ey,cross]
  apply Prod.ext
  · grind
  apply Prod.ext <;> grind

def eX (f : Rat) := x f*(y f+z f)
def eY (f : Rat) := y f*(x f+z f)
def eZ (f : Rat) := z f*(x f+y f)

theorem electricReadout (f : Rat) :
    eX f = x f*(y f)^2 ∧ eY f=y f*(x f)^2 ∧
    eZ f= -(x f*y f) ∧ eX f+eY f+eZ f=0 := by
  simp only [x,y,z,eX,eY,eZ]
  repeat' constructor
  all_goals grind

/-- The physically independent electric curvature from signed axial
plaquettes is the same as Gauss applied to the one-link K readings. -/
theorem independentElectric (b f : Rat) :
    b^2*x f*y f+b^2*z f*x f=b^2*eX f ∧
    b^2*x f*y f+b^2*y f*z f=b^2*eY f ∧
    b^2*y f*z f+b^2*z f*x f=b^2*eZ f := by
  simp only [eX,eY,eZ]
  repeat' constructor
  all_goals grind

def weyl (f fp : Rat) := 8*((eX f)^2+(eY f)^2+(eZ f)^2-2*fp^2)

theorem nodeInvariant (a : Rat) : weyl 0 a=3/4-16*a^2 := by
  simp only [weyl,eX,eY,eZ,x,y,z]
  grind

theorem antinodeInvariant : weyl (1/4) 0=117/256 := by decide +kernel

theorem nodeNegative (a : Rat) (h : 1≤a^2) : weyl 0 a<0 := by
  rw [nodeInvariant]
  grind

theorem signIncompatibleWithPureElectric (r a b c : Rat) (h : r<0) :
    r≠8*(a^2+b^2+c^2) := by
  have ha := OrderedRing.sq_nonneg (a:=a)
  have hb := OrderedRing.sq_nonneg (a:=b)
  have hc := OrderedRing.sq_nonneg (a:=c)
  grind

end LQG.Geometry.ALMDustGowdyMagneticJet
