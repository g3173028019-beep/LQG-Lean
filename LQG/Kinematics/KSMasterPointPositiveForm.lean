import Std.Tactic

/-! Positive-form null lemma underlying the actual Master
point-kernel identification, and bounded point compression. -/
namespace LQG.Kinematics.KS.MasterPointPositiveForm
open Lean.Grind

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- For a positive symmetric form with diagonal q(x,x)=0,
every mixed coefficient q(x,y) is zero. The proof evaluates the
positive form on (q(y,y)+1)x-q(x,y)y, avoiding division or
an unproved Schwarz inequality. -/
theorem null_mixed (a b : R) (hb : 0≤b)
    (hpos : ∀ u v : R, 0≤2*u*v*a+v^2*b) : a=0 := by
  by_cases ha : a=0
  · exact ha
  · have hsq : 0<a^2 := by
      by_cases hp : 0<a
      · have hh : 0<a*a := OrderedRing.mul_pos hp hp
        grind
      · have hn : 0< -a := by grind
        have hh : 0<(-a)*(-a) := OrderedRing.mul_pos hn hn
        grind
    have hbp : 0<b+2 := by grind
    have hprod : 0<(b+2)*a^2 := OrderedRing.mul_pos hbp hsq
    have h := hpos (b+1) (-a)
    have hid : 2*(b+1)*(-a)*a+(-a)^2*b= -( (b+2)*a^2) := by grind only
    rw [hid] at h
    grind

/-- Positive real/imaginary mixed parts: apply to test vectors y
and i y in a complex sesquilinear form. -/
theorem complex_null_mixed (re im b : R) (hb:0≤b)
    (hr : ∀ u v : R, 0≤2*u*v*re+v^2*b)
    (hi : ∀ u v : R, 0≤2*u*v*im+v^2*b) :
    re=0 ∧ im=0 := by
  exact ⟨null_mixed re b hb hr,null_mixed im b hb hi⟩

end
section
variable {A : Type} [Ring A]

/-- Exact point-sector observable commutation. The genuine
spectral point projection P satisfies MP=PM=0 on the domain. -/
theorem point_compression (M P B : A)
    (hl : M*P=0) (hr : P*M=0) :
    M*(P*B*P)=0 ∧ (P*B*P)*M=0 := by
  constructor
  · rw [← Semiring.mul_assoc M (P*B) P, ← Semiring.mul_assoc M P B, hl]
    simp [Semiring.zero_mul]
  · rw [Semiring.mul_assoc (P*B) P M, hr, Semiring.mul_zero]

theorem point_compression_commutes (M P B : A)
    (hl:M*P=0) (hr:P*M=0) :
    M*(P*B*P)=(P*B*P)*M := by
  have h:=point_compression M P B hl hr
  rw [h.1,h.2]

end
end LQG.Kinematics.KS.MasterPointPositiveForm
