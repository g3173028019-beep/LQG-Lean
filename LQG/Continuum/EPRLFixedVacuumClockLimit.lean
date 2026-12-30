import Init.Grind
open Lean.Grind

namespace LQG.Continuum.EPRLFixedVacuumClockLimit

/-! Each defect costs one power of the local error, not one extensive
normalization. The exact subset sum can then be controlled for a
macroscopic number of semiclassical cells. -/
def allChoices (x : Rat) : Nat → Rat
 | 0 => 1
 | n+1 => allChoices x n+x*allChoices x n

def nonemptyChoices (x : Rat) : Nat → Rat
 | 0 => 0
 | n+1 => nonemptyChoices x n+x*allChoices x n

theorem subtractFlat (x:Rat) (n:Nat) :
 nonemptyChoices x n=allChoices x n-1 := by
 induction n with
 | zero => change (0:Rat)=1-1; decide +kernel
 | succ n h => simp only [nonemptyChoices,allChoices];rw [h];grind

theorem positiveChoices (x:Rat) (hx:0≤x) (n:Nat) : 0≤allChoices x n := by
 induction n with
 | zero => change (0:Rat)≤1; decide +kernel
 | succ n h => have w:=Rat.mul_nonneg hx h;simp only [allChoices];grind

theorem binomialEnvelope (x:Rat) (hx:0≤x) (n:Nat) :
 (1-(n:Rat)*x)*allChoices x n≤1 := by
 induction n with
 | zero => simp [allChoices];decide +kernel
 | succ n h =>
    have p:=positiveChoices x hx n
    have q:0≤(n:Rat)+1 := by grind
    have r:=Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg q hx) hx) p
    simp only [Semiring.natCast_succ,allChoices]
    grind

theorem importantExponents :
 (1/2:Rat)-300/65536>2/5 ∧ (2/5:Rat)-1/3=1/15 ∧ (1/3:Rat)<2/5 := by decide +kernel

theorem fixedMetricScale (h lam c a : Rat) (z:lam*h^3=c) :
 lam * (h^2*a)^2 = h*c*a^2 := by
 rw [←z];grind

end LQG.Continuum.EPRLFixedVacuumClockLimit
