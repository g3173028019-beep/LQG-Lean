import Std.Tactic

/-! SU(2)-neutral three-current Dirac detector: exact adjoint
invariance, cubic response coefficient and limiting Wick noise. -/
namespace LQG.Kinematics.KS.EYMNeutralDetector
open Lean.Grind
variable {R : Type} [CommRing R]

structure V (R : Type) where
  x : R
  y : R
  z : R

def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : V R) : V R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def triple (a b c : V R) := dot a (cross b c)
def act (x y z a : V R) : V R := ⟨dot x a,dot y a,dot z a⟩

/-- Covariance of the actual three-data contraction under a simultaneous
color rotation, not invariance of each of the three colored tests. -/
theorem determinant_covariance (x y z a b c : V R) :
    triple (act x y z a) (act x y z b) (act x y z c) =
      triple x y z * triple a b c := by
  simp only [triple,dot,cross,act]
  grind only

theorem adjoint_invariance (x y z a b c : V R)
    (h : triple x y z=1) :
    triple (act x y z a) (act x y z b) (act x y z c)=triple a b c := by
  rw [determinant_covariance,h]
  grind

def scale (t : R) (a : V R) : V R := ⟨t*a.x,t*a.y,t*a.z⟩
theorem three_projector_factor (a b c : V R) :
    triple (scale 4 a) (scale 4 b) (scale 4 c)=64*triple a b c := by
  simp only [triple,dot,cross,scale]
  grind only

theorem free_wick_noise : (6:Rat)*(1/2)^3=3/4 := by decide +kernel
end LQG.Kinematics.KS.EYMNeutralDetector
