import Std
namespace LQG.Canonical.CubicDustNullSmearing
/-- Polynomial mask underlying extraction of one finite offset from
a bounded-coefficient combination of finitely many fixed Fourier tests. -/
def mask (z : Rat) : List Rat → Rat
  | [] => 1
  | a :: l => (z-a)*mask z l
theorem vanishes (z : Rat) (xs : List Rat) (h : z ∈ xs) : mask z xs=0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rcases h with ha | hx
    · subst a; simp [mask] <;> grind
    · simp [mask,ih hx]
theorem masked_patch (w a b c : Rat) (h : a=0 ∨ b=0 ∨ c=0) : w*a*b*c=0 := by
  rcases h with ha | hb | hc <;> simp_all
/-- At an exact signed null point, the double-root derivative is a
chiral primitive; the distant signed Euclidean scalar row survives. -/
theorem chiral_weight (e f a b : Rat) :
    (2*e)*(2*f)*(a/512-b/512)= e*f*(a-b)/128 := by grind
end LQG.Canonical.CubicDustNullSmearing
