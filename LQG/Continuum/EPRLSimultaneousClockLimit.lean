import Init.Grind

namespace LQG.Continuum.EPRLSimultaneousClockLimit

/-! The finite-product error accounting used for a common spin/refinement
limit; no estimate for a growing Hessian is inserted as an assumption. -/
def prod (p : Nat → Rat) : Nat → Rat
 | 0 => 1
 | n+1 => prod p n * p n

def telesc (p q : Nat → Rat) : Nat → Rat
 | 0 => 0
 | n+1 => telesc p q n * p n + prod q n * (p n - q n)

theorem telescope (p q : Nat → Rat) (n : Nat) :
 prod p n-prod q n=telesc p q n := by
 induction n with
 | zero => change (1:Rat)-1=0; decide +kernel
 | succ n h =>
   simp only [prod,telesc]
   rw [←h]
   grind

def majorant (b δ : Rat) : Nat → Rat
 | 0 => 0
 | n+1 => b * majorant b δ n + δ * b^n

theorem finiteBound (b δ : Rat) (n : Nat) :
 b * majorant b δ n = (n:Rat) * δ * b^n := by
 induction n with
 | zero => simp [majorant]
 | succ n h =>
   simp only [majorant, Lean.Grind.Semiring.natCast_succ, Rat.pow_succ]
   grind

theorem dominates (b δ : Rat) (E:Nat→Rat) (hb:0≤b)
 (h0:E 0≤0) (hs:∀ n,E (n+1)≤b*E n+δ*b^n) (n : Nat) :
 E n ≤ majorant b δ n := by
 induction n with
 | zero => simpa [majorant] using h0
 | succ n ih =>
    have h:=Rat.mul_nonneg hb (show 0≤majorant b δ n-E n by grind)
    have q:=hs n
    simp only [majorant]
    grind

theorem localSlack :
 (1/2:Rat)-3302/10000>1/6 ∧ (300/65536:Rat)<1/8 ∧
 (1/4:Rat)-300/65536>1/8 ∧ (1+352/625:Rat)<2 := by decide +kernel

end LQG.Continuum.EPRLSimultaneousClockLimit
