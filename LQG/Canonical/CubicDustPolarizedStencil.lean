import Std
namespace LQG.Canonical.CubicDustPolarizedStencil
-- A=4vY_x^z, B=4vY_z^x; -16v L=A*B.
def scaledEnergy (lo hi ilo ihi : Rat) : Rat := (ilo-ihi)*(hi-lo)
theorem true_energy (lo hi ilo ihi : Rat) (hl : lo*ilo=1) (hh : hi*ihi=1) : (lo*hi)*scaledEnergy lo hi ilo ihi=(hi-lo)^2 := by
  have hs : (lo*hi)*(ilo-ihi)=hi-lo := by
    calc
      (lo*hi)*(ilo-ihi) = (lo*ilo)*hi-(hi*ihi)*lo := by grind
      _ = hi-lo := by rw [hl,hh]; grind
  calc
    (lo*hi)*scaledEnergy lo hi ilo ihi = ((lo*hi)*(ilo-ihi))*(hi-lo) := by unfold scaledEnergy; grind
    _ = (hi-lo)^2 := by rw [hs]; grind
theorem parity_split (f : Nat → Rat) (h : ∀ y, f (y+2)=f y) (k : Nat) : f (2*k)=f 0 ∧ f (2*k+1)=f 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · calc
        f (2*(k+1)) = f (2*k+2) := by congr 1 <;> omega
        _ = f (2*k) := h _
        _ = f 0 := ih.1
    · calc
        f (2*(k+1)+1) = f ((2*k+1)+2) := by congr 1 <;> omega
        _ = f (2*k+1) := h _
        _ = f 1 := ih.2
theorem score_split (a b u v : Rat) : (a+b)*(b*u^2+a*v^2)-a*b*(u+v)^2=(b*u-a*v)^2 := by grind
end LQG.Canonical.CubicDustPolarizedStencil
