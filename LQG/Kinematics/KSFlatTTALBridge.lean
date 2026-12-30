import Std.Tactic

/-! Actual SO(3) adjoint link gap at weak nonzero Barbero curvature,
and the vanishing flat-triad Gauss source of symmetric TT data. -/
namespace LQG.Kinematics.KS.FlatTTALBridge
open Lean.Grind

variable {R : Type} [CommRing R]
structure V where
  x : R
  y : R
  z : R
def n2 (a : V (R:=R)) := a.x^2+a.y^2+a.z^2
def sub (a b : V (R:=R)) : V (R:=R) := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def rotZ (c s : R) (v : V (R:=R)) : V (R:=R) :=
  ⟨c*v.x-s*v.y,s*v.x+c*v.y,v.z⟩
def rotX (c s : R) (v : V (R:=R)) : V (R:=R) :=
  ⟨v.x,c*v.y-s*v.z,s*v.y+c*v.z⟩

theorem adjoint_z_defect (c s : R) (v : V (R:=R)) (h:c^2+s^2=1) :
    n2 (sub (rotZ c s v) v)=2*(1-c)*(v.x^2+v.y^2) := by
  cases v
  simp only [n2,sub,rotZ] at *
  grind only

theorem adjoint_x_defect (c s : R) (v : V (R:=R)) (h:c^2+s^2=1) :
    n2 (sub (rotX c s v) v)=2*(1-c)*(v.y^2+v.z^2) := by
  cases v
  simp only [n2,sub,rotX] at *
  grind only

def flatGauss (a b c : V (R:=R)) : V (R:=R) :=
  ⟨2*(c.y-b.z),2*(a.z-c.x),2*(b.x-a.y)⟩

/-- This is the actual [a_i,E^i] source, with E the flat oriented
identity triad. Symmetric tensor data need no leading longitudinal
electric repair in the zero-curvature limit. -/
theorem symmetric_flat_gauss (a b c : V (R:=R))
    (h₁:a.y=b.x) (h₂:a.z=c.x) (h₃:b.z=c.y) :
    flatGauss a b c=⟨0,0,0⟩ := by
  unfold flatGauss
  congr 1 <;> grind only

end LQG.Kinematics.KS.FlatTTALBridge
