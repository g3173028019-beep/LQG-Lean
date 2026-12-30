import Std
namespace LQG.SpinFoam.GeometricWedgeBisection
open Lean.Grind Std
variable {K : Type} [CommRing K]
/-- Squared length and endpoint dot products of m=(1-t)x+t y. -/
def mid (t u v c : K) := (1-t)^2*u+2*t*(1-t)*c+t^2*v
def left (t u c : K) := (1-t)*u+t*c
def right (t v c : K) := (1-t)*c+t*v
def gram (u v c : K) := u*v-c^2
def chord (u v c : K) := u+v-2*c
/-- R is a squared orthogonal offset. -/
def outer (R u v c : K) := R*chord u v c+gram u v c

theorem gram_split (t u v c : K) :
    gram u (mid t u v c) (left t u c)=t^2*gram u v c ∧
    gram (mid t u v c) v (right t v c)=(1-t)^2*gram u v c := by
  unfold gram mid left right; constructor <;> grind only

theorem chord_split (t u v c : K) :
    chord u (mid t u v c) (left t u c)=t^2*chord u v c ∧
    chord (mid t u v c) v (right t v c)=(1-t)^2*chord u v c := by
  unfold chord mid left right; constructor <;> grind only

theorem outer_split (R t u v c : K) :
    outer R u (mid t u v c) (left t u c)=t^2*outer R u v c ∧
    outer R (mid t u v c) v (right t v c)=(1-t)^2*outer R u v c := by
  obtain ⟨A,B⟩:=gram_split t u v c; obtain ⟨C,D⟩:=chord_split t u v c
  unfold outer; rw [A,B,C,D]; constructor <;> grind only
#print axioms outer_split
end LQG.SpinFoam.GeometricWedgeBisection
