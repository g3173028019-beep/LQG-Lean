import LQG.Kinematics.KSQSDBCCFixedTimeClock

/-! True positive-space single-readout probability from the stronger
vector estimate at finite scalar displacement.  The energy calibration
does not require commuting the initial geometric clock with its energy. -/
namespace LQG.Kinematics.KS.QSDProbabilisticTick
open Lean.Grind

/-- Eigenvalue weights and *squared* readout errors for the finite
actual positive-sector spectral measure. -/
def loss : List (Rat×Rat) → Rat
  | [] => 0
  | a::xs => a.1*a.2+loss xs
def outside (r : Rat) : List (Rat×Rat) → Rat
  | [] => 0
  | a::xs => (if r≤a.2 then a.1 else 0)+outside r xs

theorem true_spectral_tail (r : Rat) (xs : List (Rat×Rat))
    (hn : ∀ a ∈ xs, 0≤a.1 ∧ 0≤a.2) :
    r*outside r xs ≤ loss xs := by
  induction xs with
  | nil => simp [outside,loss]
  | cons a xs ih =>
    have ha := hn a (by simp)
    have ht := ih (by intro x hx; exact hn x (by simp [hx]))
    by_cases hr : r≤a.2
    · have hab := Rat.mul_le_mul_of_nonneg_right hr ha.1
      simp [outside,loss,hr]
      grind
    · have hab := Rat.mul_le_mul_of_nonneg_right ha.2 ha.1
      simp [outside,loss,hr]
      grind

section
variable {A : Type} [Ring A]
/-- Left and right energy wings give the same unit calibration once
both raw readout errors are retained in their actual order. -/
theorem calibration_residual (u b k t : A)
    (uk : u*k=1) (ku : k*u=1) (ut : u*t=t*u) :
    u*(b-t*k)+(b-t*k)*u = u*b+b*u-(t+t) := by
  calc
    _ = u*b+b*u-((u*t)*k+t*(k*u)) := by grind
    _ = u*b+b*u-(t*(u*k)+t*(k*u)) := by rw [ut, Semiring.mul_assoc t u k]
    _ = _ := by rw [uk,ku]; grind

/-- Within the physical positive band the conserved frequency is a
genuine observable; projection is on the readout, not the input energy. -/
theorem band_residual (p b k : A) (pk : p*k=k*p) (pp : p*p=p) :
    (p*b*p-k)*p=p*(b-k)*p := by
  have h1 : (p*b*p)*p=(p*b)*p := by rw [Semiring.mul_assoc (p*b) p p, pp]
  have h2 : (p*k)*p=k*p := by rw [pk, Semiring.mul_assoc k p p, pp]
  calc
    _ = (p*b*p)*p-k*p := by grind
    _ = (p*b)*p-(p*k)*p := by rw [h1,h2]
    _ = _ := by grind
end
end LQG.Kinematics.KS.QSDProbabilisticTick
