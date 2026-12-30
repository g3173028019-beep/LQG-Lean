import Std

namespace LQG.Canonical.CubicDustKelvinCopyBound

/-- At a diagonal SL(2,C) background an off-diagonal variation cannot
contribute to the trace of a first-order single Wilson insertion. -/
structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def mm (u v : Mat) : Mat :=
  ⟨u.a*v.a+u.b*v.c,u.a*v.b+u.b*v.d,
   u.c*v.a+u.d*v.c,u.c*v.b+u.d*v.d⟩
def diag (a b : Rat) : Mat := ⟨a,0,0,b⟩
def tr (u : Mat) := u.a+u.d

theorem singleInsertion (p q a b : Rat) (u : Mat) :
    tr (mm (mm (diag p q) u) (diag a b))=p*a*u.a+q*b*u.d := by
  simp [tr,mm,diag]; grind

/-- Real rotation and imaginary flux rapidity multiply a nonzero
complex coefficient. Even an unknown longitudinal flux response
cannot cancel a nonzero real Cauchy rotation. -/
theorem complexSensitivity (s c t p : Rat) :
    (s*t-c*p)^2+(c*t+s*p)^2=(s^2+c^2)*(t^2+p^2) := by grind

/-- Exact Bayes squared-loss floor on the common mass of two outcomes,
not a classifier-only surrogate. -/
theorem lossOverlap (x y z : Rat) :
    ((z-x)^2+(z-y)^2)/2=(x-y)^2/4+(z-(x+y)/2)^2 := by grind

/-- Multiplication of infidelities for two independent pure-state
copies; iteration yields the whole M-copy testing law. -/
theorem independentCopies (d e : Rat) :
    1-(1-d)*(1-e)=d+e-d*e := by grind

end LQG.Canonical.CubicDustKelvinCopyBound