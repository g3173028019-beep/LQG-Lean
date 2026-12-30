import Lean

/-! Algebra behind an indefinite-K power-dual chart and the oriented
vacuum pseudoscalar readout. Shape reconstruction and the continuum
holonomy/clock estimates are in the paired analytic note. -/
namespace LQG.Geometry.ALMDustPowerDualChiralGowdy
open Lean.Grind

structure V where
  x : Rat
  y : Rat
  z : Rat
structure Sym where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  yz : Rat
  zx : Rat

def sub (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def b (K : Sym) (u v : V) : Rat :=
  K.xx*u.x*v.x + K.yy*u.y*v.y + K.zz*u.z*v.z +
  K.xy*(u.x*v.y+u.y*v.x) + K.yz*(u.y*v.z+u.z*v.y) +
  K.zx*(u.z*v.x+u.x*v.z)
def powD (K : Sym) (c p : V) := b K p p-2*b K c p+b K c c

theorem actualSquaredForm (K : Sym) (c p : V) :
    powD K c p=b K (sub p c) (sub p c) := by
  simp only [powD,b,sub]
  grind

theorem powerFace (K : Sym) (c d p q : V) (hc : powD K c p=powD K c q)
    (hd : powD K d p=powD K d q) : b K (sub d c) (sub p q)=0 := by
  have hrec : (powD K c p-powD K c q)-(powD K d p-powD K d q)
      =2*b K (sub d c) (sub p q) := by
    simp only [powD,b,sub]
    grind
  rw [hc,hd] at hrec
  grind

/-- Two independent edges of a common face both annihilate the actual
K-displacement; a zero displacement is expressly allowed. -/
theorem powerTriangle (K : Sym) (c d p q r : V)
    (hpq : powD K c p=powD K c q) (hpr : powD K c p=powD K c r)
    (kpq : powD K d p=powD K d q) (kpr : powD K d p=powD K d r) :
    b K (sub d c) (sub p q)=0 ∧ b K (sub d c) (sub p r)=0 :=
  ⟨powerFace K c d p q hpq kpq,powerFace K c d p r hpr kpr⟩

def detP (f g : Rat) := 1/4-f^2-g^2
def X (f : Rat) := 1/2+f
def Y (f : Rat) := 1/2-f
def Z (f g : Rat) := -detP f g
def trK (f g : Rat) := X f+Y f+Z f g

theorem constraints (f g f' g' : Rat) :
    X f*Y f-g^2=detP f g ∧
    (trK f g)^2-((X f)^2+(Y f)^2+2*g^2+(Z f g)^2)=0 ∧
    (Z f g-trK f g)-(Z f' g'-trK f' g')=0 := by
  simp only [X,Y,Z,detP,trK]
  repeat' constructor
  all_goals grind

theorem electricBlock (f g : Rat) :
    trK f g*X f-((X f)^2+g^2)=detP f g*(1/2-f) ∧
    trK f g*Y f-((Y f)^2+g^2)=detP f g*(1/2+f) ∧
    trK f g*g-(X f*g+g*Y f)= -detP f g*g ∧
    trK f g*Z f g-(Z f g)^2= -detP f g := by
  simp only [X,Y,Z,detP,trK]
  repeat' constructor
  all_goals grind

/-- K-cofactor on this vacuum slice is minus the electric Weyl.
The Ad-curvature's quadratic term can therefore be removed with a
separately observed open-link K, even when off-diagonal terms mix. -/
theorem cofMinusElectric (f g : Rat) :
    Y f*Z f g= -(detP f g*(1/2-f)) ∧
    X f*Z f g= -(detP f g*(1/2+f)) ∧
    -g*Z f g= -(-detP f g*g) ∧ X f*Y f-g^2= -(-detP f g) := by
  simp only [X,Y,Z,detP]
  repeat' constructor
  all_goals grind

def E_dot_B (f g fp gp : Rat) :=
  (detP f g*(1/2-f))*(-gp)+(detP f g*(1/2+f))*gp+
   2*(-detP f g*g)*fp

/-- θ is the transverse polarization angle. Unlike the circular-loop
calibration, θ' need not be constant. -/
theorem handed (f g om : Rat) :
    E_dot_B f g (-om*g) (om*f)=2*om*detP f g*(f^2+g^2) := by
  simp only [E_dot_B]
  grind

theorem calibrated (f g om : Rat) (h : f^2+g^2=1/16) :
    16*E_dot_B f g (-om*g) (om*f)=3*om/8 := by
  rw [handed]
  have t : detP f g=3/16 := by simp only [detP]; grind
  rw [t,h]
  grind

theorem helicity (f g fp gp : Rat) :
    E_dot_B f (-g) fp (-gp)=-(E_dot_B f g fp gp) := by
  simp only [E_dot_B,detP]
  grind

/-- Area measured by a loop of side d with mesh h=d^10; O(hd) route
and axial projection error contributes O(d^9) after division by area. -/
theorem squareWindow (d : Rat) :
    d^2*d^9=d^10*d ∧ d^2*d=d^3 := by constructor <;> grind

end LQG.Geometry.ALMDustPowerDualChiralGowdy
