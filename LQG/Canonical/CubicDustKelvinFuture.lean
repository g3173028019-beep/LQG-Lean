import Std

namespace LQG.Canonical.CubicDustKelvinFuture

inductive Ax where | x | y | z
deriving DecidableEq

def allA : List Ax := [.x,.y,.z]

/-- Actual oriented class-A structure constants in an orthonormal
eigenframe for Bianchi VII_0, n1=0. This is not a zero-curvature ansatz. -/
def bracket (m n : Rat) : Ax → Ax → Ax → Rat
  | .z,.x,.y => m
  | .x,.z,.y => -m
  | .x,.y,.z => n
  | .y,.x,.z => -n
  | _,_,_ => 0

def g2 (m n : Rat) (i j k : Ax) : Rat :=
  bracket m n i j k-bracket m n j k i+bracket m n k i j

def scalar4 (m n : Rat) : Rat :=
  (allA.map fun i => (allA.map fun j => (allA.map fun l =>
    g2 m n j j l*g2 m n i l i - g2 m n i j l*g2 m n j l i
    -2*bracket m n i j l*g2 m n l j i).sum).sum).sum

/-- Contract all 27 curvature contributions directly from Koszul. -/
theorem spatialScalar (m n : Rat) : scalar4 m n = -2*(m-n)^2 := by
  simp [scalar4, allA, g2, bracket]
  <;> grind

/-- D=(2/3)theta²-2e from the Gauss constraint, differentiated along
normal proper time. q is |shear|², s=tr S, p=shear:S. -/
theorem defectEvolution (t e q s p : Rat) :
    4*t/3*(-t^2/3-q-(e+s)/2)
    -2*(-t*e-t*s/3-p) =
    -2*t/3*(2*t^2/3-2*e)-4*t*q/3+2*p := by grind

/-- The eigenvalue lower bound does not assume isotropic expansion. -/
theorem leastExpansion (l m n : Rat) :
    (3*l+(l+m+n))*((l+m+n)-l) =
    2*((l+m+n)^2-(l^2+m^2+n^2))+(m-n)^2 := by grind

theorem effectiveRaychaudhuri (t d q s : Rat) :
    -t^2/3-q-((t^2/3-d/2)+s)/2 = -t^2/2+d/4-q-s/2 := by grind

end LQG.Canonical.CubicDustKelvinFuture