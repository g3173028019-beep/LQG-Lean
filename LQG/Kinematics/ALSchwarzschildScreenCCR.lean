import Std.Tactic

/-! Finite-dimensional kernel of the finite-time curvature Fock
screen argument. Positive-energy uniqueness and locality are not
replaced by these elementary rank/commutation identities. -/
namespace LQG.Kinematics.SchwarzschildScreenCCR
open Lean.Grind
variable {R : Type} [CommRing R]

theorem calderon_rows (a b c d x y : R) :
    d*(a*x+b*y)-b*(c*x+d*y)=(a*d-b*c)*x ∧
    a*(c*x+d*y)-c*(a*x+b*y)=(a*d-b*c)*y := by grind

/-- Almost everywhere in positive frequency the two physical
scattering rows are independent; therefore no complex positive
energy amplitude can vanish in both rows at that frequency. -/
theorem null_rows_zero (a b c d x y inv : R)
    (unit:inv*(a*d-b*c)=1) (first:a*x+b*y=0) (second:c*x+d*y=0) :
    x=0 ∧ y=0 := by
  obtain ⟨l,h⟩ := calderon_rows a b c d x y
  have hx : (a*d-b*c)*x=0 := by grind
  have hy : (a*d-b*c)*y=0 := by grind
  constructor
  · calc x=(inv*(a*d-b*c))*x := by rw [unit]; grind
         _=inv*((a*d-b*c)*x) := by grind
         _=0 := by rw [hx]; grind
  · calc y=(inv*(a*d-b*c))*y := by rw [unit]; grind
         _=inv*((a*d-b*c)*y) := by grind
         _=0 := by rw [hy]; grind

theorem one_row_null (a b t : R) : a*(b*t)+b*(-a*t)=0 := by grind

/-- A genuinely local operation commuting with an arbitrary
measured product leaves that product unchanged under conjugation.
No Hilbert tensor factorization of spatial regions is assumed. -/
theorem commutant_conjugation {A : Type} (mul : A→A→A) (one : A)
    (assoc : ∀ a b c, mul (mul a b) c=mul a (mul b c))
    (unit : ∀ a, mul a one=a) (w wi observable : A)
    (inverse:mul wi w=one) (comm:mul wi observable=mul observable wi) :
    mul (mul wi observable) w=observable := by rw [comm,assoc,inverse,unit]

end LQG.Kinematics.SchwarzschildScreenCCR
