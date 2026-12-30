import Std

/-! Polynomial moment bridge for the exact Euler-Gamma representation:
eta is an auxiliary continuous variable, not the physical spin meter. -/
namespace LQG.Continuum.EPRLBareGammaTransfer

def mOne (k : Rat) := k+1
def mTwo (k : Rat) := (k+1)*(k+2)
theorem spinMoment (k : Rat) : mOne k-1=k := by
  dsimp [mOne];grind
theorem squaredSpinMoment (k : Rat) :
    mTwo k-3*mOne k+1=k^2 := by
  dsimp [mOne,mTwo];grind
theorem trueCasimirMoment (k : Rat) :
    (mTwo k-mOne k-1)/4=(k/2)*(k/2+1) := by
  dsimp [mOne,mTwo];grind

theorem tailBudget (all low high small mass : Rat)
    (hl : 0≤low) (hh : 0≤high) (hs : 0≤small) (h₀ : low+high=all)
    (h₁ : mass≤small*low+high) :
    mass≤small*all+high := by
  have p:=Rat.mul_nonneg hs hh
  have q : small*all=small*low+small*high := by rw [←h₀, Rat.mul_add]
  grind

end LQG.Continuum.EPRLBareGammaTransfer
