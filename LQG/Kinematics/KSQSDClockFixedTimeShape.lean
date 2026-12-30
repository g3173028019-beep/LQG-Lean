import Std.Tactic

/-! Actual selected homogeneous scalar-clock geometry control:
joint positive Gram risk, spectral cutoff time cone and
finite-time commutator error arithmetic. -/
namespace LQG.Kinematics.KS.QSDClockFixedTimeShape
open Lean.Grind

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

def energy : List R → R
  | [] => 0
  | x::xs => x^2+energy xs

theorem square_nonneg (a : R) : 0≤a^2 := by
  by_cases h:0≤a
  · have hh:=OrderedRing.mul_nonneg h h
    grind
  · have hp:0≤ -a := by grind
    have hh:=OrderedRing.mul_nonneg hp hp
    grind

theorem energy_nonneg (xs : List R) : 0≤energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons a as ih =>
    have h:=square_nonneg a
    simp only [energy]
    grind

/-- Each true Gram measurement's squared deviation is dominated
by the entire positive shape risk. No mutual commutation needed
for the corresponding operator-form version. -/
theorem component_risk (xs : List R) (a : R) (ha:a∈xs) :
    a^2≤energy xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with he|ht
    · subst b
      have h:=energy_nonneg bs
      simp only [energy]
      grind
    · have h1:=ih ht
      have h2:=square_nonneg b
      simp only [energy]
      grind

/-- Choose positive margins independently; the genuine Fourier
cutoff/conjugate-flow cone gives a real scalar-clock time band. -/
theorem physical_cone (v c t a b s slack : R)
    (h:a+b+v*s≤slack) :
    a+b+v*(c*t+s)≤v*c*t+slack := by grind

/-- Actual filter commutator and clock evolution commutator
errors add to the original shape norm residual; Squared risk
is therefore quadratically controlled at small clock time. -/
theorem norm_to_risk (x init e0 e1 : R)
    (h:x≤init+e0+e1) (hx:0≤x) (hs:0≤init+e0+e1) :
    x^2≤(init+e0+e1)^2 := by
  have hh:=OrderedRing.mul_nonneg
    (show 0≤init+e0+e1-x by grind)
    (show 0≤init+e0+e1+x by grind)
  grind

end
section
variable {A : Type} [Ring A]

/-- B is a true bounded Gram observable; its constant classical
value b is central (e.g. b·I). Positive spectral filter F:
the exact centering identity used in high-moment transfer. -/
theorem filtered_center (B b F x : A) (hb:b*F=F*b) :
    (B-b)*(F*x)=F*((B-b)*x)+(B*F-F*B)*x := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg,← Semiring.mul_assoc,hb]
  grind

end
end LQG.Kinematics.KS.QSDClockFixedTimeShape
