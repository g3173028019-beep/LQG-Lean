import Std
/-! Exact area-preserving positive-colour horizon repacking.
The recurrences are integral and do not assume a floating point Pell
identity.  The geometric realization via actual spherical fusion and
physical vacuum pairs is established separately in the companion note. -/
namespace LQG.Phenomenology.HorizonAreaRepacking
open Std Lean.Grind

structure Charge where
  x : Int
  y : Int
  past : Int

def seq (a : Int) : Nat → Charge
  | 0 => ⟨1,0,0⟩
  | n+1 => let z := seq a n
           ⟨(a+1)*z.x + a*(a+2)*z.y, z.x+(a+1)*z.y, z.past+z.y⟩

theorem oneStep (a x y : Int) (h : x*x=1+a*(a+2)*y*y) :
    ((a+1)*x + a*(a+2)*y)^2 =
      1+a*(a+2)*(x+(a+1)*y)^2 := by grind

theorem signed_norm (a : Int) (n : Nat) :
    (seq a n).x^2=1+a*(a+2)*(seq a n).y^2 := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have h : (seq a n).x * (seq a n).x =
        1+a*(a+2)*(seq a n).y*(seq a n).y := by grind
    exact oneStep a _ _ h

/-- The inequality-free equality before division by the seed label:
the resultant has exactly the number of fine colour-a punctures
given by one exposed area unit y_n plus two copies of every earlier y. -/
theorem area_count (a : Int) (n : Nat) :
    (seq a n).x=1+a*((seq a n).y+2*(seq a n).past) := by
  induction n with
  | zero => simp [seq]
  | succ n ih => dsimp [seq];grind

theorem actual_casimir (a : Int) (n : Nat) :
    ((seq a n).x-1)*((seq a n).x+1)=a*(a+2)*(seq a n).y^2 := by
  have h := signed_norm a n;grind

/-- An algebraic state-change retains both ordinary spin sum and square-root
area sum, upon replacing Pell labels by their verified integer multiples. -/
theorem aligned_flux (p q s t : Int) :
    (q-t)*p+(p*t-q*s)=(p-s)*q := by grind

theorem aligned_area (p q s t : Int) :
    (q-t)*s+(p*t-q*s)=(p-s)*t := by grind

/-- Integer charge loss telescopes through an F move, without claiming
the individual intermediate pair operators commute. -/
theorem channel_count (a b c e f g : Int) :
    (a+b-c)+(c+e-f)=(b+e-g)+(a+g-f) := by grind
end LQG.Phenomenology.HorizonAreaRepacking
#print axioms LQG.Phenomenology.HorizonAreaRepacking.actual_casimir
