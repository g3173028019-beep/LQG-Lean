import Std
namespace LQG.Canonical.CubicDustVectorVacuumBracket
structure Q where
  r : Rat
  x : Rat
  y : Rat
  z : Rat
def prod (a b : Q) : Q :=
  ⟨a.r*b.r-a.x*b.x-a.y*b.y-a.z*b.z,
   a.r*b.x+a.x*b.r+a.y*b.z-a.z*b.y,
   a.r*b.y+a.y*b.r+a.z*b.x-a.x*b.z,
   a.r*b.z+a.z*b.r+a.x*b.y-a.y*b.x⟩
def conj (q : Q) : Q := ⟨q.r,-q.x,-q.y,-q.z⟩
def X (c u : Rat) : Q := ⟨c,u,0,0⟩
def Y (c u : Rat) : Q := ⟨c,0,u,0⟩
def ex : Q := ⟨0,1,0,0⟩
def ey : Q := ⟨0,0,1,0⟩
def ez : Q := ⟨0,0,0,1⟩
def farX (c u : Rat) (a : Q) : Rat :=
  -(prod (prod (prod (prod (X c u) (Y c u)) (conj (X c u))) a) (conj (Y c u))).y
def farY (c u : Rat) (a : Q) : Rat :=
  (prod (prod (prod (prod (X c u) a) (Y c u)) (conj (X c u))) (conj (Y c u))).y
def eight (c u : Rat) : Rat :=
  let f := c^2*u^2;
  -(farX c u ey * (f*(c^2-u^2)) + farX c u ez * (2*f*c*u) - farY c u ex * (f*(c^2-u^2)) + farY c u ez * (2*f*c*u))
theorem plaquetteBracket (c u : Rat) : eight c u = c^2*u^2*(c^2+u^2)^3 := by
  dsimp [eight,farX,farY,prod,conj,X,Y,ex,ey,ez]
  grind
theorem unitSphere (c u : Rat) (h : c^2+u^2=1) : eight c u=c^2*u^2 := by
  rw [plaquetteBracket,h]; grind
theorem exactPoint : eight (3/5) (4/5)=144/625 := by decide +kernel
theorem flatControl : eight 1 0=0 := by decide +kernel
end LQG.Canonical.CubicDustVectorVacuumBracket
