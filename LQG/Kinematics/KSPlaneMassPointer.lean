import LQG.Kinematics.WilsonPetalOrientation

/-! Gauge-invariant triad and true fundamental transport for a
flat-orbit Einstein vacuum quasilocal mass. -/
namespace LQG.Kinematics.KS.PlaneMassPointer
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R : Type} [CommRing R]

/-- The actual spin link is c+a j+b k; the transported outward
triad is obtained by conjugation, not by an independent direction. -/
def link (c a b : R) : Q R := ⟨c,⟨0,a,b⟩⟩
def normal : Q R := ⟨0,⟨1,0,0⟩⟩
def read (c a b : R) : Q R :=
  ((link c a b).prod normal).prod (link c a b).bar
theorem actual_pointer (c a b : R) :
    read c a b=⟨0,⟨c^2-a^2-b^2,2*b*c,-2*a*c⟩⟩ := by
  apply Q.ext <;> dsimp [read,link,normal,Q.prod,Q.bar,V.scale,V.plus,V.neg,V.dot,V.cross] <;> grind

/-- The measurable quadratic has the same trapping sign for any
non-blind arc, without branch selection for the link logarithm. -/
theorem trapping_signal (s u v gamma : R) :
    (-s*u)^2-gamma^2*(s*v)^2=s^2*(u^2-gamma^2*v^2) := by grind

/-- Vacuum warped-product equations say R*box R=-|grad R|² and
d|grad R|²=(box R)dR. Their local mass derivative therefore vanishes. -/
theorem vacuum_mass (r g d dg lap : R) (hf:r*lap+g=0) (hb:dg=lap*d) :
    d*g+r*dg=0 := by
  rw [hb]
  calc
    _ = (r*lap+g)*d := by grind
    _ = 0 := by rw [hf]; grind

/-- Both null expansions use one and the same measured pair of slopes. -/
theorem null_product (k v : R) : (k+v)*(k-v)=k^2-v^2 := by grind

/-- Spin-two thermal smoothing contributes one *known isotropic*
background, not a false change of trapping sign. Use the common
tripled spin-component second moment in this denominator-free statement. -/
theorem heat_subtraction (e u v gamma : R) :
    (1+e*(3*u^2-1))-gamma^2*(1+e*(3*v^2-1))-
      (1-e)*(1-gamma^2)=3*e*(u^2-gamma^2*v^2) := by grind
end LQG.Kinematics.KS.PlaneMassPointer