import LQG.Canonical.CubicDustKelvinFuture

namespace LQG.Canonical.CubicDustKelvinTides
open CubicDustKelvinFuture

/-- Ricci contraction Ric(j,k)=Σ_i <R(e_i,e_j)e_k,e_i>,
with g2=twice the Koszul connection and the original VII_0 brackets. -/
def ric4 (m n : Rat) (j k : Ax) : Rat :=
  (allA.map fun i => (allA.map fun l =>
    g2 m n j k l*g2 m n i l i - g2 m n i k l*g2 m n j l i
    - 2*bracket m n i j l*g2 m n l k i).sum).sum

def diag4 (m n : Rat) : Ax → Ax → Rat
  | .x,.x => -2*(m-n)^2
  | .y,.y =>  2*(m-n)*(m+n)
  | .z,.z => -2*(m-n)*(m+n)
  | _,_ => 0

theorem fullSpatialRicci (m n : Rat) (j k : Ax) :
    ric4 m n j k = diag4 m n j k := by
  cases j <;> cases k <;> simp [ric4,diag4,allA,g2,bracket] <;> grind

/-- For B=H I+v⊗e_x with v transverse, the tracefree symmetric
and skew pieces carry equal Frobenius square even when |v| diverges. -/
theorem nilpotentShearTwist (y z : Rat) :
    2*(y/2)^2+2*(z/2)^2=(y^2+z^2)/2 ∧
    (y/2)^2+(-y/2)^2+(z/2)^2+(-z/2)^2=(y^2+z^2)/2 := by grind

/-- Two linearly independent FLRW Jacobi functions a and a I,
I'=1/a². The numerator form avoids dividing by a formal variable. -/
theorem jacobiFundamental (a v d I I1 I2 : Rat)
    (h : a*I2+2*v*I1=0) :
    a*(d*I+2*v*I1+a*I2)=d*(a*I) := by
  calc
    _=d*(a*I)+a*(a*I2+2*v*I1) := by grind
    _=_ := by rw [h]; grind

theorem jacobiWronskian (a v I I1 : Rat) (h : a^2*I1=1) :
    a*(v*I+a*I1)-v*(a*I)=1 := by
  calc
    _=a^2*I1 := by grind
    _=_ := h

end LQG.Canonical.CubicDustKelvinTides