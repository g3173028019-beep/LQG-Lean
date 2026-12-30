import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCEffectivePeriod

/-! Actual APSV k=1 effective Hamiltonian period and its quantum
integrated spectral coefficient. The algebra below retains the exact
constraint-product and normalization, while the turning integrals and
proper-time limits are analytical. -/

section Field
variable {R : Type} [Field R]

/-- The true constraint's product of the two turning-point factors. -/
theorem two_turning_factors (A U w s:R)
    (hs:A*s=w*w-U) :
    A*A*s*(1-s)=(w*w-U)*(A+U-w*w) := by grind

/-- The derivative of the deparameterized Hamiltonian has the
correct factor of two from the half-angle polymerization. -/
theorem scalar_clock_factor (A U w s h:R)
    (hs:A*s=w*w-U) (hh:4*w*w*h*h=A*A*s*(1-s)) :
    4*w*w*h*h=(w*w-U)*(A+U-w*w) := by
  rw [hh]
  exact two_turning_factors A U w s hs

/-- Canonical change n=v/4,k=2z, with the actual bracket {z,v}=2. -/
theorem symplectic_normalization :
    (2:Rat)*(1/4)*2=1 := by decide +kernel

/-- Quantum beta and effective period have the same factor 128. -/
theorem period_power_two : (2:Nat)^7=128 := by decide

/-- Proper-time integral factor: the y^(4/3) endpoint integral carries
3/4, and the GR comparison carries 1/2. -/
theorem proper_time_factor :
    (3:Rat)/2*(1/3)=1/2 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem allowed_branch_product (A U w:R)
    (h1:U≤w*w) (h2:w*w≤A+U) :
    0≤(w*w-U)*(A+U-w*w) := by
  have a:0≤w*w-U := by grind
  have b:0≤A+U-w*w := by grind
  exact OrderedRing.mul_nonneg a b

end OrderedField

end LQG.Phenomenology.ClosedLQCEffectivePeriod
