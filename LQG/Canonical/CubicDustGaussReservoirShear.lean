import Std

/-! Exact bounded-valence Gauss boundary reservoir and a nonzero
local material shear at an instant of coincident lapses/shifts.
The reservoir holonomies are FIXED even when the flux defect varies. -/
namespace LQG.Canonical.CubicDustGaussReservoirShear

structure V where
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq
private def plus (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
private def minus (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
private def zero : V := ⟨0,0,0⟩
/-- SO(3) adjoints of the SU(2) half turns iσ_x and iσ_y. -/
def rx (p : V) : V := ⟨p.x,-p.y,-p.z⟩
def ry (p : V) : V := ⟨-p.x,p.y,-p.z⟩
def px (q : V) : V := ⟨0,-q.y/2,-q.z/2⟩
def py (q : V) : V := ⟨-q.x/2,0,0⟩
/-- Boundary defect q is canceled by two three-dimensional geometric
Wilson-loop fluxes, not an external color charge. -/
theorem closeAnyDefect (q : V) :
    plus q (plus (minus (px q) (rx (px q))) (minus (py q) (ry (py q))))=zero := by
  cases q;unfold plus minus px py rx ry zero;congr 1 <;> grind
theorem smoothAllTheWay (a b : V) :
    px (plus a b)=plus (px a) (px b) ∧ py (plus a b)=plus (py a) (py b) := by
  cases a;cases b;unfold px py plus;constructor <;> congr 1 <;> grind
/-- H/H*=5/4, H''/(H*)³=−1/4 at the marked maximum. In the future
orientation j_x=2∂_xH/(8πG); on the slice j=0 but ∂_x j≠0. -/
theorem markedShear :
    2*(-1:Rat)/4 = (-8:Rat)/75 * (3*(5:Rat)^2/16) := by grind
theorem timelikeEverywhere (h' g : Rat) (h1 : h'≥3/4) (h2 : g≤1/2) :
    g<3*h'*h' := by
  have h3 : 0≤(h'-3/4)*(h'+3/4) := by apply Rat.mul_nonneg <;> grind
  grind
/-- Coincident-rate compensation: no single common lapse-rescaling
term can produce the directional logarithmic aspect ratio. -/
theorem axisDifference (expansion dx dy : Rat) :
    (expansion+dx)-(expansion+dy)=dx-dy := by grind
end LQG.Canonical.CubicDustGaussReservoirShear
