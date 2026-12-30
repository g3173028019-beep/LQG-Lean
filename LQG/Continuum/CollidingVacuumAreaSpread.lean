import Init.Grind

/-! Facing vacuum waves compactified on a transverse torus. Interacting GR
orbit area meets the true gauge-invariant separating-surface AL area spectrum.
The spectral obstruction concerns relative fluctuations, not a bounce. -/
namespace LQG.Continuum.CollidingVacuumAreaSpread

/-- At one vertex t,u,d are doubled resultant spins. Actual area squared in
units of a simple puncture prefactor, multiplied by 16, is raw16. -/
def raw16 (u d t : Rat) := 2*u*(u+2)+2*d*(d+2)-t*(t+2)
theorem clebsch_floor_slack (u d t : Rat) :
 raw16 u d t - ((u-d)^2+2*(u+d)) = (u+d-t)*(u+d+t+2) := by
 unfold raw16
 grind
def floorNat (u d : Nat) := (u-d)*(u-d)+(d-u)*(d-u)+2*(u+d)
theorem one_nonzero_vertex (u d : Nat) (h : 0<u+d) : 3 ≤ floorNat u d := by
 by_cases h2 : 2≤u+d
 · unfold floorNat
   omega
 · have hcases : (u=1 ∧ d=0) ∨ (u=0 ∧ d=1) := by omega
   rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem lone_separating_vertex (a b : Nat) (h : 0<a+b) : 8 ≤ floorNat (2*a) (2*b) := by
 by_cases h2 : 2≤a+b
 · unfold floorNat
   omega
 · have hcases : (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by omega
   rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
theorem separating_gap_is_attained : raw16 2 0 2=8 ∧ 2^2*(3:Rat)>8 := by decide +kernel

def first : List (Rat × Rat) → Rat
| [] => 0
| (p,x)::r => p*x + first r
def second : List (Rat × Rat) → Rat
| [] => 0
| (p,x)::r => p*x^2 + second r
def slack (gap : Rat) : List (Rat × Rat) → Rat
| [] => 0
| (p,x)::r => p*x*(x-gap) + slack gap r
theorem variance_slack (gap : Rat) (xs : List (Rat × Rat)) :
 second xs - (first xs)^2 =
   (first xs)*(gap-first xs) + slack gap xs := by
 have hs : second xs = gap*first xs + slack gap xs := by
  induction xs with
  | nil => simp [first, second, slack] <;> grind
  | cons a t ih =>
    rcases a with ⟨p,x⟩
    simp only [first,second,slack]
    grind
 grind
theorem exact_zero_gap_states (p g : Rat) :
 first [(1-p,0),(p,g)]=p*g ∧
 second [(1-p,0),(p,g)]-(first [(1-p,0),(p,g)])^2 = p*(1-p)*g^2 := by
 simp only [first, second]
 grind

def orbit (a b : Rat) := a^2+b^2-1
theorem geometric_ratio : orbit (577/816) (577/816)=1/332928 ∧
 (83232:Rat)*(1/332928)=1/4 ∧ (1-(1/4:Rat))/(1/4)=3 := by decide +kernel
#print axioms lone_separating_vertex
#print axioms variance_slack
#print axioms geometric_ratio
end LQG.Continuum.CollidingVacuumAreaSpread
