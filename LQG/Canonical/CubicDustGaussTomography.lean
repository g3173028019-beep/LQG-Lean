import Std.Tactic

namespace LQG.Canonical.CubicDustGaussTomography

/-- Real test matrix. No determinant assumption is needed for this relation. -/
structure M where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def tr (x : M) := x.a+x.d
def mm (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩

/-- The missing cyclic order of a three-loop readout is obtained from
the measured pair traces, single traces and the ascending orientation. -/
theorem twoOrders (x y z : M) :
    tr (mm (mm x y) z)+tr (mm (mm y x) z) =
    tr x*tr (mm y z)+tr y*tr (mm x z)+tr z*tr (mm x y)-tr x*tr y*tr z := by
  simp only [tr,mm]
  grind

def tri (a b d : Rat) : M := ⟨a,b,0,d⟩

/-- A common nilpotent shear may be invisible to traces: simultaneous
upper triangular labels cannot be reconstructed off the real Gauss level. -/
theorem diagonalShadow (a b d e f h i j l : Rat) :
    tr (mm (mm (tri a b d) (tri e f h)) (tri i j l))=a*e*i+d*h*l := by
  simp [tri,tr,mm] <;> grind

structure GI where
  re : Rat
  im : Rat
  deriving DecidableEq

def plus (x y : GI) : GI := ⟨x.re+y.re,x.im+y.im⟩
def times (x y : GI) : GI := ⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re⟩
def R (v : Rat) : GI := ⟨v,0⟩
def I (v : Rat) : GI := ⟨0,v⟩

structure GC where
  a : GI
  b : GI
  c : GI
  d : GI

def prod (x y : GC) : GC :=
  ⟨plus (times x.a y.a) (times x.b y.c),plus (times x.a y.b) (times x.b y.d),
   plus (times x.c y.a) (times x.d y.c),plus (times x.c y.b) (times x.d y.d)⟩
def ct (x : GC) : GI := plus x.a x.d

def xBoost (c s : Rat) : GC := ⟨R c,R s,R s,R c⟩
def yBoost (c s : Rat) : GC := ⟨R c,I (-s),I s,R c⟩
def zBoost (c z : Rat) : GC := ⟨R (c+z),R 0,R 0,R (c-z)⟩

/-- The sign of the third boost is genuinely absent at single and
two-cycle order in three perpendicular real Gauss fluxes. -/
theorem shortWords (c s z : Rat) :
    ct (zBoost c z)=R (2*c) ∧ ct (prod (xBoost c s) (zBoost c z))=R (2*c^2) ∧
    ct (prod (yBoost c s) (zBoost c z))=R (2*c^2) ∧
    ct (prod (xBoost c s) (yBoost c s))=R (2*c^2) := by
  simp only [ct,prod,xBoost,yBoost,zBoost,plus,times,R,I,GI.mk.injEq]
  grind

/-- The oriented three-cycle Wilson trace carries the missing pseudoscalar.
Setting z=±s gives an imaginary separation of 4*s^3, not a quadratic one. -/
theorem orientedWord (c s z : Rat) :
    ct (prod (prod (xBoost c s) (yBoost c s)) (zBoost c z)) =
      ⟨2*c^3,2*s^2*z⟩ := by
  simp only [ct,prod,xBoost,yBoost,zBoost,plus,times,R,I,GI.mk.injEq]
  grind

theorem oppositeReadouts (c s : Rat) :
    (ct (prod (prod (xBoost c s) (yBoost c s)) (zBoost c s))).im -
    (ct (prod (prod (xBoost c s) (yBoost c s)) (zBoost c (-s)))).im=4*s^3 := by
  rw [orientedWord,orientedWord]
  grind

end LQG.Canonical.CubicDustGaussTomography
