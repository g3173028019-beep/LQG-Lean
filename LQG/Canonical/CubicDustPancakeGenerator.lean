import Std

namespace LQG.Canonical.CubicDustPancakeGenerator

/-- D is the neighboring radius-weighted sine difference, U is the adjacent
cosine difference; this expression contains no cotangent and no inverse radius. -/
def scaledNormal (c s W D U : Rat) : Rat :=
  -(c*c)*(2*c*s)*D/16 + W*c*c*(c*c-s*s)*U/4

/-- The three differentiated symplectic terms. The second and third terms
cannot be dropped by imposing Gauss before forming the true insertion. -/
def normalBeforeCancel (c s k W D U : Rat) : Rat :=
  -(k*c*s)*D/16 - W*c*s*U/8 + W*k*k*c*s*U/8

theorem normalCancellation (c s k W D U : Rat) (hk : k*s=c) :
    (2*c*s)*normalBeforeCancel c s k W D U = scaledNormal c s W D U := by
  dsimp [normalBeforeCancel, scaledNormal]
  grind

/-- This is the exact exceptional denominator in the double-K expression.
All equalities are cleared of divisions, so the kernel need not extend a
Gauss chart across a zero-volume site. The physical result uses r,t>0. -/
theorem clearedDoubleK (r t B az A P : Rat) (h : P=r*az) :
    r * (r*(B*B+az*az) + 2*A*t*t*B) =
      r*(r*B*B+2*A*t*t*B) + P*P := by
  rw [h]
  grind

/-- r = a (delta+d(1-cos x)). Exact identity showing why sin^2(x)/r
does not grow as delta tends to zero, even with the cell center off the pin. -/
theorem pinFactor (a d delta z sn : Rat) (ht : z*z+sn*sn=1) :
    a*(delta+d*(1-z))*(1+z) - a*d*sn*sn = a*delta*(1+z) := by
  grind

/-- Source-normal finite witness, independently calculated by full two-direction
nilpotent-jet differentiation of all four clovers and all four volumes. -/
theorem varRadiusVarAngle :
    scaledNormal (3/5) (4/5) (9/4)
      (((2/7)+(1/18001))*(12/13)-((7/5)+(2/7))*(24/25))
      ((5/13)-(7/25)) = 23880774699/1023806875000 := by decide +kernel

/-- Factor relating the two positive clock densities on a positive timelike
cell, independent of the constant used to normalize the momentum. -/
theorem rootSplit (f h d : Rat) (hb : h*h=f*f-d*d) :
    (f-h)*(f+h)=d*d := by grind

end LQG.Canonical.CubicDustPancakeGenerator
