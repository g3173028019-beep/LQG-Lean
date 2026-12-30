import Lean

/-! Recover the intrinsic metric of a genuine rectangular Kuhn
tetrahedron from its unordered four old-face area Casimirs. The
calibration does not identify the resulting operator with AL volume. -/
namespace LQG.Geometry.ALMUnorderedMetricCalibration
open Lean.Grind

/-- In chain order all squared doubled areas have the same positive
cross-face gap. Their pairing is determined by the increasing areas. -/
theorem pairGap (A B C : Rat) (h : A≤C) (b : 0≤B) :
    A*B≤B*C ∧ A*(B+C)≤C*(A+B) ∧
    A*(B+C)-A*B=A*C ∧ C*(A+B)-B*C=A*C := by
  have hn := OrderedRing.mul_nonneg (show 0≤C-A by grind) b
  constructor
  · grind
  constructor <;> grind

/-- Area products give the squares of the positive squared stretches.
No orientation or chain address enters except exchanging endpoints. -/
theorem reconstructedSquares (A B C U V D : Rat)
    (u : U=A*B) (v : V=B*C) (d : D=A*C) :
    V*A^2=U*D ∧ D*B^2=U*V ∧ U*C^2=V*D := by
  rw [u,v,d]
  constructor <;> grind

theorem productsRecover (A B C : Rat) :
    ((A*B)*(B*C)*(A*C))=(A*B*C)^2 := by grind

/-- The physical tetrahedron volume is sqrt(ABC)/6. The fourth
power is an ordinary polynomial in the three measured products. -/
theorem volumeFourth (A B C U V W X vol : Rat)
    (u : U=A*B) (v : V=B*C) (w : W=A*(B+C)) (x : X=C*(A+B))
    (hv : 36*vol^2=A*B*C) :
    2592*vol^4=U*V*(W+X-U-V) := by
  have h : (36*vol^2)^2=(A*B*C)^2 := by rw [hv]
  rw [u,v,w,x]
  grind

/-- The actual two large-face excesses need not coincide after rounding.
Their midpoint is the unique least-squares fitted excess for fixed
small faces. -/
theorem fitError (U V W X d : Rat) :
    (W-U-d)^2+(X-V-d)^2 =
      2*(d-(W+X-U-V)/2)^2+((W-U)-(X-V))^2/2 := by grind

theorem fitMin (U V W X d : Rat) :
    ((W-U)-(X-V))^2/2≤(W-U-d)^2+(X-V-d)^2 := by
  rw [fitError]
  have hn := OrderedRing.sq_nonneg (a:=d-(W+X-U-V)/2)
  grind

theorem fitUnique (U V W X d : Rat)
    (h : (W-U-d)^2+(X-V-d)^2 = ((W-U)-(X-V))^2/2) :
    2*d=W+X-U-V := by
  rw [fitError] at h
  have h0 : (d-(W+X-U-V)/2)^2=0 := by grind
  grind

theorem fitResiduals (U V W X d : Rat) (hd : 2*d=W+X-U-V) :
    2*(W-(U+d))=(W-U)-(X-V) ∧
    2*(X-(V+d))=-((W-U)-(X-V)) := by
  constructor <;> grind

/-- Uniform error of a rounded gap from the original geometric one. -/
theorem gapError (u v w x d U V W X e : Rat)
    (hw : w-u=d) (hx : x-v=d) (e0 : 0≤e)
    (a : -e≤U-u ∧ U-u≤e) (b : -e≤V-v ∧ V-v≤e)
    (c : -e≤W-w ∧ W-w≤e) (f : -e≤X-x ∧ X-x≤e) :
    -2*e≤(W+X-U-V)/2-d ∧ (W+X-U-V)/2-d≤2*e := by grind

theorem positiveFit (d e D : Rat) (h : 2*e<d)
    (he : -2*e≤D-d) : 0<D := by grind

/-- Exact Casimir rounding error at j=k*a+epsilon. The identity is
dimensionless if the actual areas have been scaled by k. -/
theorem casimirError (j k a epsilon : Rat) (h : j=k*a+epsilon) :
    j*(j+1)-k^2*a^2=k*a*(2*epsilon+1)+epsilon*(epsilon+1) := by
  rw [h];grind

theorem casimirUpper (j z e : Rat) (h : j=z+e) (hz : 0≤z)
    (he : -1/2≤e ∧ e≤1/2) :
    -1/4≤j*(j+1)-z^2 ∧ j*(j+1)-z^2≤2*z+3/4 := by
  have he1 := OrderedRing.mul_nonneg hz (show 0≤2*e+1 by grind)
  have he2 := OrderedRing.mul_nonneg hz (show 0≤1-2*e by grind)
  have he3 := OrderedRing.sq_nonneg (a:=e+1/2)
  have he4 := OrderedRing.mul_nonneg (show 0≤1/2-e by grind)
      (show 0≤e+3/2 by grind)
  rw [h]
  constructor <;> grind

/-- Finite color-area estimators are stable under a simultaneous
rescaling of the area products. -/
theorem scaleProducts (r U V D : Rat) :
    (r*U)*(r*V)*(r*D)=r^3*(U*V*D) := by grind

end LQG.Geometry.ALMUnorderedMetricCalibration
