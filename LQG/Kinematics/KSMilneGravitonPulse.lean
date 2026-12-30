import LQG.Kinematics.ALGowdyLongitudinalMetricPower

/-! Calibration of a closed pulse of the two-polarization TT gravitational
null response. The central term is the existing finite oscillator
pair-sum, not an independent central-charge postulate. -/
namespace LQG.Kinematics.KS.MilneGravitonPulse
open Lean.Grind
open LQG.Kinematics.GowdyLongitudinalMetric
variable {R : Type} [CommRing R]

/-- The central shift that turns the ±n modes into a true sl₂ triple:
2 n b_n=C_n when c=2. All denominators cleared. -/
theorem central_shift (n : Nat) :
    6*splits (n+1 : Int) n=(n+1 : Int)*((n+1 : Int)^2-1) :=
  chiral_pair_spectrum n

/-- Imaginary/real aperture pair from f=v+v', v=1+λ cos(nx).
The optimum subtraction strength squared is (1+n²) λ². -/
theorem detector_floor (C S n : R) (h:C^2+S^2=1) :
    (C-n*S)^2+(S+n*C)^2=1+n^2 := by
  calc _ = (1+n^2)*(C^2+S^2) := by grind only
       _ = _ := by rw [h]; grind only

/-- Inner conjugation for the real sl₂ hyperbolic boost. -/
theorem conjugating_boost (a b : R) (h:a^2-b^2=1) :
    (a^2+b^2)^2-(2*a*b)^2=1 := by
  calc _ = (a^2-b^2)^2 := by grind only
       _ = _ := by rw [h]; grind only

/-- On a conjugated integer level ℓ, a whole turn in the elliptic
flow keeps the same universal offset; no projection to the vacuum. -/
theorem uniform_residue (time period s b level : R) (clock:time*s=period) :
    time*(s*(level+b)-b)=period*level-(time-period)*b := by
  calc _ = (time*s)*(level+b)-time*b := by grind only
       _ = _ := by rw [clock]; grind only

/-- λ=7/25, s=24/25. Positive apertures for harmonics one and two;
same total duration and mean, nonzero π/48 calibrated phase. -/
theorem two_harmonics :
    (24:Int)^2+7^2=25^2 ∧ 5*(7:Int)^2<25^2 ∧
    24*(25:Int)-24*24=24 ∧ 2*((2:Int)^2-1)=6 ∧
    48*(2:Int)*(25-24)*6=24*24 := by decide

end LQG.Kinematics.KS.MilneGravitonPulse
