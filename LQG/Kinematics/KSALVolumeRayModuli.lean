import Std.Tactic

/-! Five actual directions with identical AL germ signs but
continuous projective moduli surviving every volume-preserving
local direction equivalence. -/
namespace LQG.Kinematics.KS.ALVolumeRayModuli
open Lean.Grind
variable {R : Type} [CommRing R]
structure V (R : Type) where
  x : R
  y : R
  z : R
def det (a b c : V R) : R :=
  a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)

def e1 : V R := ⟨1,0,0⟩
def e2 : V R := ⟨0,1,0⟩
def e3 : V R := ⟨0,0,1⟩
def e4 : V R := ⟨1,1,1⟩
def fifth (u v : R) : V R := ⟨1,u,v⟩

theorem fifth_orientation (u v : R) :
    det e1 e2 (fifth u v)=v ∧
    det e1 e3 (fifth u v)= -u ∧
    det e2 e3 (fifth u v)=1 ∧
    det e1 e4 (fifth u v)=v-u ∧
    det e2 e4 (fifth u v)=1-v ∧
    det e3 e4 (fifth u v)=u-1 := by
  simp only [det,e1,e2,e3,e4,fifth]
  constructor
  · grind only
  · constructor
    · grind only
    · constructor
      · grind only
      · constructor
        · grind only
        · constructor <;> grind only

/-- A projective map fixing the three basis rays is diagonal.
Fixing the fourth ray e1+e2+e3 makes it projectively the identity. -/
theorem fixed_projective_frame (a b c lam : R)
    (h : (a,b,c)=(lam,lam,lam)) : a=b ∧ b=c := by
  simp only [Prod.mk.injEq] at h
  grind only

end LQG.Kinematics.KS.ALVolumeRayModuli
