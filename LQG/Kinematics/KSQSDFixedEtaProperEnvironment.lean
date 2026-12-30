import LQG.Kinematics.KSQSDFixedEtaActiveRefinementTransfer
import LQG.Kinematics.KSQSDGrowingChartProperContrast
import LQG.Kinematics.KSQSDNearStretchedResonantBridge

/-! Fixed eta, actual almost-scalar large coarse volume.
The active finite environment is retained; its true
zero-volume sector gives the macro-proper scaled limit. -/
namespace LQG.Kinematics.KS.QSDFixedEtaProperEnvironment
open Lean.Grind

section
variable {R:Type} [Ring R]

/-- Exact cross-block environment decomposition at a
fixed old coarse spectral value. -/
theorem local_spectral_block (l v h d k:R) :
    l*(1+v)-h*k = l+l*v-h*k := by
  rw [Semiring.left_distrib,Semiring.mul_one]

/-- Actual normal-form squared frequency: subtracting the
old λ leaves the volume detuning and true local action. -/
theorem detuning_block (l v h k:R) :
    (l+l*v-h*k)-l=l*v-h*k := by grind

end

/-- Chosen large-volume powers β=9/5, active cap α=1/20:
β+3.5γ<2 for γ=1/20; the first full approximation error
after multiplying by macro phase j² has exponent
3+4.5α−2β<0 (denominator forty). -/
theorem macro_power_margin :
    (79:Nat)<80 ∧ 129<144 ∧ 9<10 := by decide +kernel

/-- The true time comparison error is the sum of the
bounded-generator approximation and zero-cluster leakage. -/
theorem proper_transfer_error (err a b c:Rat)
    (h:err≤a+b+c) (ha:a≤1/100) (hb:b≤1/100) (hc:c≤1/100) :
    err≤3/100 := by grind

/-- A uniformly positive rate bin's conditional
probability error is controlled by numerator and
denominator errors, both of which are retained. -/
theorem conditional_cross_term (n d n' d':Rat) :
    n*d'-n'*d=(n-n')*d'+n'*(d'-d) := by grind

end LQG.Kinematics.KS.QSDFixedEtaProperEnvironment

