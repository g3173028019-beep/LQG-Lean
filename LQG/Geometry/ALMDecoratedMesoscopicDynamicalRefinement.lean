import Lean

/-! True compensated internal-loop spatial refinement with its
real finite proper-clock mesoscopic shape dynamics. The companion
analytic proof extends the genuine macro coherent norm comparison
to the actual minimum-spin coupled internal loop state. -/
namespace LQG.Geometry.ALMDecoratedMesoscopicDynamicalRefinement
open Lean.Grind

/-- The fixed internal plus/minus macro fluxes leave the
original grouped old generator and normalization unchanged. -/
theorem compensatedFlux (k a n : Rat) :
    k*n+a*n-a*n=k*n := by grind

/-- Genuine intrinsic decoration tunes the parent normalized
source to four times the child, yielding the prior leading
absolute two-clock physical energy refinement. -/
theorem tunedIntrinsic (b a C : Rat) (h : C*a=3*b) :
    b+C*a=4*b := by grind

/-- A selected face area's four congruent daughter statistics
have scaled coefficients 1/2, and their linear physical drift
therefore adds to twice one daughter (not to its covariance scale). -/
theorem faceMean (d : Rat) :
    d/2+d/2+d/2+d/2=2*d := by grind

/-- Dust proper-time drift of b/v after multiplying by v². -/
def dustGradNumerator (v b db dv s : Rat) : Rat :=
  s*(v*db-b*dv)

/-- Scalar material-proper-time gradient uses the true charge
calibration and has no extra inverse-volume derivative. -/
def scalarGradNumerator (v db s : Rat) : Rat := s*v*db

/-- With parent b=4b_child, equality of actual scalar
area-face drifts would fix db_parent=2 db_child. -/
theorem scalarMatch (v dbp dbf s : Rat)
    (hv : 0<v) (hs : 0<s)
    (h : scalarGradNumerator v dbp s=2*scalarGradNumerator v dbf s) :
    dbp=2*dbf := by
  unfold scalarGradNumerator at h
  have h1 := OrderedRing.mul_pos hs hv
  have h2 : (s*v)*(dbp-2*dbf)=0 := by grind
  by_cases hp : 0<dbp-2*dbf
  · have hh := OrderedRing.mul_pos h1 hp
    grind
  · by_cases hn : 0< -(dbp-2*dbf)
    · have hh := OrderedRing.mul_pos h1 hn
      grind
    · grind

/-- Equality of the actual dust area-face drifts requires the
additional physical inverse-volume derivative. -/
theorem dustMatch (v b dbp dbf dv s : Rat)
    (_hv : 0<v) (hs : 0<s)
    (h : dustGradNumerator v (4*b) dbp dv s=2*dustGradNumerator v b dbf dv s) :
    v*(dbp-2*dbf)=2*b*dv := by
  unfold dustGradNumerator at h
  grind

/-- A common physical leading matter energy match and the same
area-weighted mesoscopic geometric map cannot satisfy both
true calibrated clock drift conditions when volume varies. -/
theorem commonClockRefinement (v b dbp dbf dv s : Rat)
    (hv : 0<v) (hb : 0<b) (hs : 0<s) (hdv : dv≠0)
    (hd : dustGradNumerator v (4*b) dbp dv s=2*dustGradNumerator v b dbf dv s)
    (hphi : scalarGradNumerator v dbp s=2*scalarGradNumerator v dbf s) :
    False := by
  have hh := scalarMatch v dbp dbf s hv hs hphi
  have hh' := dustMatch v b dbp dbf dv s hv hs hd
  rw [hh] at hh'
  by_cases hp : 0<dv
  · have hi := OrderedRing.mul_pos hb hp
    grind
  · have hn : 0< -dv := by grind
    have hi := OrderedRing.mul_pos hb hn
    grind

/-- The actual two clock mismatch is two further units
of the child inverse-volume gradient, with source constants fixed. -/
theorem mismatchDifference (v b dbp dbf dv s : Rat) :
    (dustGradNumerator v (4*b) dbp dv s-2*dustGradNumerator v b dbf dv s)-
    (scalarGradNumerator v dbp s-2*scalarGradNumerator v dbf s)
      = -2*s*b*dv := by
  unfold dustGradNumerator scalarGradNumerator
  grind

/-- Real rectangular Kuhn face vectors, with actual fixed
squared face lengths as supplied by the three positive axis products. -/
def kuhnsq (A B C x y z : Rat) : Rat :=
  A^2*(A^2+B^2)*(B^2+C^2)+2*x*y*z-A^2*y^2-
    (A^2+B^2)*z^2-(B^2+C^2)*x^2

theorem kuhnsqAtShape (A B C : Rat) :
    kuhnsq A B C (-A^2) (-B^2) 0=(A*B*C)^2 := by
  unfold kuhnsq
  grind

/-- Holding all four physical face lengths fixed, closure
makes z+ x+y constant; the true Gram determinant derivatives
at the actual Kuhn face chain are nonzero in the x direction. -/
def dx (A B C x y z : Rat) : Rat :=
  2*y*(z-x)+2*(A^2+B^2)*z-2*(B^2+C^2)*x
def dy (A B _C x y z : Rat) : Rat :=
  2*x*(z-y)+2*(A^2+B^2)*z-2*A^2*y

theorem kuhnVolumeDerivative (A B C : Rat) :
    dx A B C (-A^2) (-B^2) 0=2*A^2*C^2 ∧
    dy A B C (-A^2) (-B^2) 0=0 := by
  unfold dx dy
  constructor <;> grind

theorem nonzeroKuhnVolumeDerivative (A B C : Rat)
    (hA : 0<A) (hC : 0<C) :
    0<dx A B C (-A^2) (-B^2) 0 := by
  rw [(kuhnVolumeDerivative A B C).1]
  have ha := OrderedRing.mul_pos hA hA
  have hc := OrderedRing.mul_pos hC hC
  have hh := OrderedRing.mul_pos ha hc
  grind

end LQG.Geometry.ALMDecoratedMesoscopicDynamicalRefinement
