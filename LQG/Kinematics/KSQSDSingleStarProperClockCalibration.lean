import Std.Tactic

/-! Single positive QSD star: the Jordan product of clock rate with
field derivative reduces to the squared-frequency current. The physical
coefficient is checked independently of an arbitrary square-root law.
The notation uses the reference tetrahedral F of length sqrt(3). -/
namespace LQG.Kinematics.KS.QSDSingleStarProperClockCalibration
open Lean.Grind

section algebra
variable {A : Type} [Ring A]
def comm (a b : A) := a*b-b*a
def jordan2 (a b : A) := a*b+b*a

/-- Exactly the cancellation needed for an operator-valued clock lapse.
An averaged frequency times an averaged current would not obey it. -/
theorem proper_clock_identity (K X : A) :
    jordan2 K (comm K X) = comm (K*K) X := by
  simp only [jordan2,comm,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

/-- Smooth positive energy extension versus physical squared-clock L:
a difference killing both preparation wings is invisible even though
one area operator need not preserve the spectral band. -/
theorem energy_band_sandwich (p L K X : A)
    (hL : p*(K*K)=p*L) (hR : (K*K)*p=L*p) :
    (p*comm (K*K) X)*p=(p*comm L X)*p := by
  simp only [comm,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib, Ring.neg_mul,Ring.mul_neg]
  have h1:=congrArg (fun y:A => (y*X)*p) hL
  have h2:=congrArg (fun y:A => p*(X*y)) hR
  simp only [Semiring.mul_assoc] at h1 h2 ⊢
  grind

/-- Changing the regular reciprocal away from the measured band has no
scalar leading-volume commutator with the geometric readout. -/
theorem invariant_volume_factor (v X R : A) (h : v*X = X*v) :
    (comm v X)*R+(R*comm v X)=0 := by simp [comm,h]; grind
end algebra

section constants
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- ħκ=η, cell scale ℓ²=ηj: a scale ℓ in the true H and a coarse
1/j in area yield a proper rate of order 1/ℓ, not j or j². -/
theorem crossing_scale (ell eta j x : R) (he : ell^2=eta*j) :
    ell*(ell*x)=eta*j*x := by grind

/-- At the regular rational shape v=sqrt(2), |e0|=8/(3sqrt(2)).
a is the positive one-append coefficient of Θ/ℓ⁴ after Haar normalization. -/
theorem exact_clock_calibration (v e a : R)
    (hv : v^2=2) (her : 3*v*e=8) (ha : 2*a=v*e) :
    3*a=4 ∧ 3*v^2*a=8 := by grind

/-- An energy cutoff only below δ loses at most δ of the absolute mean
from above, even if the rejected negative portion is large. -/
theorem smooth_density_lower (m rejected kept delta : R)
    (h : m=rejected+kept) (hdrop : rejected≤delta) :
    m-delta≤kept := by grind

/-- Reference constants for the density and the spatially averaged clock
lapse. No exact volume eigenvector is assumed in applying this. -/
theorem density_scale (a v z : R) (ha : 3*a=4) (hv : v^2=2)
    (hz : 2*v^2*z=a) : 3*z=1 := by
  rw [hv] at hz
  grind

/-- If the one-star positive spectrum lies in [0,6], its variance is
at most six times the first moment. This version uses the raw second
moment bound, before any domain argument about angular area. -/
theorem bounded_clock_variance (m raw variance : R)
    (h : variance=raw-m^2) (h2 : raw≤6*m) :
    variance≤6*m := by
  have hsq : 0≤m^2 := by
    by_cases hm : 0≤m
    · have h:=OrderedRing.mul_nonneg hm hm
      grind
    · have hn : 0 ≤ -m := by grind
      have h:=OrderedRing.mul_nonneg hn hn
      grind
  grind

/-- In the regular reference units d=m/3 and 9 V²=2 C². Thus Schwarz
forces V²≤16 d Var(X), ruling out finite rate and bounded microscopic
uncertainty at vanishing normalized scalar density in this chart. -/
theorem normalized_density_tradeoff (d m v c2 x2 : R)
    (hd : m=3*d) (hv : 9*v^2=2*c2)
    (hc : c2≤24*m*x2) : v^2≤16*d*x2 := by
  rw [hd] at hc
  grind

end constants
end LQG.Kinematics.KS.QSDSingleStarProperClockCalibration
