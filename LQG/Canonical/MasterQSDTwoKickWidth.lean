import Std
namespace LQG.Canonical.MasterQSDTwoKickWidth
structure Pair where
  x : Rat
  y : Rat
def x2 : List Pair → Rat
  | [] => 0
  | p::xs => p.x^2+x2 xs
def y2 : List Pair → Rat
  | [] => 0
  | p::xs => p.y^2+y2 xs
def xy : List Pair → Rat
  | [] => 0
  | p::xs => p.x*p.y+xy xs
def wedge (p : Pair) : List Pair → Rat
  | [] => 0
  | q::xs => (p.x*q.y-p.y*q.x)^2+wedge p xs
def sos : List Pair → Rat
  | [] => 0
  | p::xs => wedge p xs+sos xs
theorem wedgeExpand (p : Pair) (xs : List Pair) : wedge p xs=p.x^2*y2 xs+p.y^2*x2 xs-2*p.x*p.y*xy xs := by
  induction xs with
  | nil => simp [wedge,x2,y2,xy] <;> grind
  | cons q xs ih => simp only [wedge,x2,y2,xy,ih]; grind
theorem finiteCauchy (xs : List Pair) : x2 xs*y2 xs-(xy xs)^2=sos xs := by
  induction xs with
  | nil => simp [x2,y2,xy,sos] <;> grind
  | cons p xs ih => simp only [x2,y2,xy,sos,wedgeExpand]; grind
theorem twoKickPolar (g p x y : Rat) : g*(y^2-4*x^2)=g*(y+2*x)*(y-2*x+p)-g*(y+2*x)*p := by grind
theorem phaseFourth (u : Rat) : (2-2*u)^2=6-8*u+2*(2*u^2-1) := by grind
theorem quarticRatio (c : Rat) : 3*(16*c-4*c)=2*(16*c+2*c) := by grind
theorem kasnerRecross (d s : Rat) (h : 8*d=3*s) : s*(8*d-3*s)=0 ∧ (2*s)*(8*d-6*s)= -6*s^2 := by rw [h]; constructor <;> grind
end LQG.Canonical.MasterQSDTwoKickWidth
