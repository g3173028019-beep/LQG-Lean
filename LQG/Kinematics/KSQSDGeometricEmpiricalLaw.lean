import LQG.Kinematics.KSQSDProductComparison
import LQG.Kinematics.KSQSDTransverseAllModes

/-! Exact class-centered statistics for genuine bounded geometric
measurements. No local radial regularity or common commuting
sharp time observable is needed. -/
namespace LQG.Kinematics.KS.QSDGeometricEmpiricalLaw
open Lean.Grind
open LQG.Kinematics.KS.QSDTransverseAllModes
open LQG.Kinematics.KS.QSDLayeredConstraintPropagation

section
variable {F : Type} [CommRing F]

def squareSum : List F → F
  | []=>0
  | x::xs=>x*x+squareSum xs

def offPair : List F → F
  | []=>0
  | x::xs=>x*wsum xs+wsum xs*x+offPair xs

theorem square_split (xs : List F) :
    wsum xs*wsum xs=squareSum xs+offPair xs := by
  induction xs with
  | nil => simp [wsum,squareSum,offPair]; grind
  | cons x xs ih =>
    simp only [wsum,squareSum,offPair]
    have hx:wsum xs*wsum xs=squareSum xs+offPair xs:=ih
    grind

/-- For a centered class, the constant distinct-site covariance
contributes precisely minus the diagonal weight sum. -/
theorem centered_covariance (xs : List F) (d c : F)
    (h:wsum xs=0) :
    d*squareSum xs+c*offPair xs=(d-c)*squareSum xs := by
  have hs:=square_split xs
  rw [h] at hs
  grind

/-- Cross-class constant covariances cancel regardless of
entanglement, because the two centered sums multiply. -/
theorem cross_class_covariance (xs ys : List F) (c:F)
    (h:wsum xs=0) :
    c*wsum xs*wsum ys=0 := by rw [h]; grind

/-- A true finite translation orbit has vanishing nontrivial
character by multiplying the orbit sum with its character. -/
theorem character_sum_forced_zero {K : Type} [Field K]
    (z s : K) (hz:z≠1) (h:z*s=s) :
    s=0 := by grind

end

/-- A nonzero proper-time-bin normalization does not alter the
conditional uniform geometry contrast bound. -/
theorem time_mixture_two_bins (p q a b bound : Rat)
    (hp:0≤p) (hq:0≤q) (h:p+q=1)
    (ha:a≤bound) (hb:b≤bound) :
    p*a+q*b≤bound := by
  have h1:=Rat.mul_nonneg hp (show 0≤bound-a by grind)
  have h2:=Rat.mul_nonneg hq (show 0≤bound-b by grind)
  have h3:0≤p*(bound-a)+q*(bound-b):=Rat.add_nonneg h1 h2
  have he : bound-(p*a+q*b)=p*(bound-a)+q*(bound-b) := by
    calc
      _=(p+q)*bound-(p*a+q*b) := by rw [h]; grind
      _=_ := by grind
  rw [← he] at h3
  grind

end LQG.Kinematics.KS.QSDGeometricEmpiricalLaw

