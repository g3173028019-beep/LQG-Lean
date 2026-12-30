import Std

namespace LQG.Canonical.ImprovedDustRefinedCharacter

/-- Gaussian integer multiplication used for the exact quarter-turn
frame measurements; the exponent identities need no trigonometry. -/
def mul (a b : Int × Int) : Int × Int :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

theorem mulAssoc (a b c : Int × Int) :
    mul (mul a b) c = mul a (mul b c) := by
  apply Prod.ext <;> simp only [mul] <;> grind

theorem mulOne (a : Int × Int) : mul a (1,0)=a := by
  cases a with
  | mk x y => simp [mul]

def power (a : Int × Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => mul (power a n) a

theorem powerAdd (a : Int × Int) (m n : Nat) :
    power a (m+n)=mul (power a m) (power a n) := by
  induction n with
  | zero => simp [power,mulOne]
  | succ n ih => rw [Nat.add_succ]; simp only [power,ih,mulAssoc]

/-- Once a q-subdivision fixes the character, any further subdivision
gives the same result by genuine edge composition. -/
theorem powerMul (a : Int × Int) (m n : Nat) :
    power a (m*n)=power (power a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.mul_succ, powerAdd, ih, power]

/-- For the same original bare angle and mass the two *measurable*
fine-axis phases are ±i. Their cubes distinguish the two velocities
because 2 μ̄ = 3/2; their squares agree exactly at the coarse level. -/
theorem oneSubdivisionResolves :
    power (0,1) 2=(-1,0) ∧ power (0,-1) 2=(-1,0) ∧
    power (0,1) 3=(0,-1) ∧ power (0,-1) 3=(0,1) := by decide

/-- Lift indices differing by an arbitrary multiple of q have exactly
the same p/q character. Conversely the noninteger residue is the
obstruction at an unresolved denominator. -/
theorem fullTurns (p q s k : Int) :
    p*(s+q*k)-p*s=q*(p*k) := by grind

/-- In units of the coarse turn, two consecutive small-edge lifts
which differ by integer k but strictly less than half a turn must
already be identical. -/
theorem smallLiftInteger (k : Int) (lo : -1<2*k) (hi : 2*k<1) :
    k=0 := by omega

end LQG.Canonical.ImprovedDustRefinedCharacter
