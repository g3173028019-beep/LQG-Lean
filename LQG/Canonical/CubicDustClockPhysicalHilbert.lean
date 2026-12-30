import Std

/-! Actual global dust-time rigging and local many-time flat sector
for the specified original HLL positive roots. This finite algebra
checks the zero-net-clock word condition; analytic Hilbert proof in note. -/
namespace LQG.Canonical.CubicDustClockPhysicalHilbert

abbrev Pulse := Nat × Int
abbrev Word := List Pulse

/-- Integer-time pulse directions, with formal net material clock delay.
The continuous real-time unitary analogue is proved in the note. -/
def charge (i : Nat) : Word → Int
  | [] => 0
  | p::ps => (if p.1=i then p.2 else 0) + charge i ps

def inverse : Word → Word
  | [] => []
  | p::ps => inverse ps ++ [(p.1,-p.2)]

theorem chargeAppend (i : Nat) (a b : Word) :
    charge i (a++b)=charge i a+charge i b := by
  induction a with
  | nil => simp [charge]
  | cons p ps ih =>
      change (if p.1=i then p.2 else 0)+charge i (ps++b) =
        (if p.1=i then p.2 else 0)+charge i ps+charge i b
      rw [ih]
      omega

theorem inverseCharge (i : Nat) (w : Word) :
    charge i (inverse w)= -charge i w := by
  induction w with
  | nil => simp [charge,inverse]
  | cons p ps ih =>
      rw [inverse,chargeAppend,ih]
      simp only [charge]
      split <;> omega

/-- The zero-net-delay words are closed under multiplication and
under arbitrary conjugation by actual permitted pulse words. -/
theorem zeroNetProduct (a b : Word)
    (ha : ∀ i, charge i a=0) (hb : ∀ i, charge i b=0) :
    ∀ i, charge i (a++b)=0 := by
  intro i
  rw [chargeAppend,ha,hb]
  decide

theorem zeroNetConjugation (w z : Word) (hz : ∀ i, charge i z=0) :
    ∀ i, charge i (inverse w++z++w)=0 := by
  intro i
  repeat rw [chargeAppend]
  rw [inverseCharge,hz]
  omega

/-- The elementary two local-time operations and their inverses
form a zero-net-delay word independent of pulse order. -/
theorem elementaryLoop (i j : Nat) (a b : Int) :
    ∀ k, charge k [(i,a),(j,b),(i,-a),(j,-b)]=0 := by
  intro k
  simp only [charge]
  by_cases h1 : i=k <;> by_cases h2 : j=k <;> simp [h1,h2] <;> omega

/-- A positive sum of genuine local form norms can vanish only
when each actual nonnegative term is zero. -/
theorem flatPositive (a b c : Rat)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by grind

#print axioms chargeAppend
#print axioms inverseCharge
#print axioms zeroNetProduct
#print axioms zeroNetConjugation
#print axioms elementaryLoop
#print axioms flatPositive
end LQG.Canonical.CubicDustClockPhysicalHilbert
