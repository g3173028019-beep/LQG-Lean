import Std.Tactic

/-! Measuring an actual tangential SO(3) Wilson rotation by
two rooted electric pulses on a gravitational spin-one-half port. -/
namespace LQG.Kinematics.KS.TetheredWilsonInterferometer
open Lean.Grind
variable {R : Type} [CommRing R]

structure Axis (R : Type) where
  x : R
  y : R
  z : R
structure Spinor (R : Type) where
  ar : R
  ai : R
  br : R
  bi : R

def dot (a b : Axis R) := a.x*b.x+a.y*b.y+a.z*b.z
def plus (s t : Spinor R) : Spinor R :=
  ⟨s.ar+t.ar,s.ai+t.ai,s.br+t.br,s.bi+t.bi⟩
def scale (c : R) (s : Spinor R) : Spinor R :=
  ⟨c*s.ar,c*s.ai,c*s.br,c*s.bi⟩
/-- Actual fundamental complex 2×2 Pauli action, with complex
components written as four real coordinates. -/
def sigma (a : Axis R) (s : Spinor R) : Spinor R :=
  ⟨a.z*s.ar+a.x*s.br+a.y*s.bi, a.z*s.ai+a.x*s.bi-a.y*s.br,
   a.x*s.ar-a.y*s.ai-a.z*s.br, a.x*s.ai+a.y*s.ar-a.z*s.bi⟩

theorem pauli_cross_transport (a b : Axis R) (s : Spinor R) :
    plus (sigma a (sigma b s)) (sigma b (sigma a s))
      =scale (2*dot a b) s := by
  cases a; cases b; cases s
  simp only [plus,sigma,scale,dot]
  congr 1 <;> grind only

/-- Twice the two-step spin projection statistics. The initial Bloch
polarization t drops out of the product of the two signed readings. -/
theorem luders_signed_correlation (t c : R) :
    (1+t)*(1+c)+(1-t)*(1+c)-(1+t)*(1-c)-(1-t)*(1-c) = 4*c := by grind only

def diagX (s x y z : R) := s^2+x^2-y^2-z^2
def diagY (s x y z : R) := s^2-x^2+y^2-z^2
def diagZ (s x y z : R) := s^2-x^2-y^2+z^2

/-- Gauge-neutral sum of the three response channels on the true unit
quaternion s+x i+y j+z k; fundamental character sign drops out. -/
theorem adjoint_trace (s x y z : R) (hn : s^2+x^2+y^2+z^2=1) :
    diagX s x y z+diagY s x y z+diagZ s x y z=(2*s)^2-1 := by
  simp only [diagX,diagY,diagZ]
  grind only

theorem center_invisible (s x y z : R) :
    diagX (-s) (-x) (-y) (-z)=diagX s x y z ∧
    diagY (-s) (-x) (-y) (-z)=diagY s x y z ∧
    diagZ (-s) (-x) (-y) (-z)=diagZ s x y z := by
  simp only [diagX,diagY,diagZ]
  constructor
  · grind only
  constructor <;> grind only

end LQG.Kinematics.KS.TetheredWilsonInterferometer
