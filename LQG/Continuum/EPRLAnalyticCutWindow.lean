import Init.Grind

namespace LQG.Continuum.EPRLAnalyticCutWindow

/-! Factorial bookkeeping for the finite-order analytic cutoff estimate.
No claim about which exponentially small steepest contour survives. -/

def rising (k : Nat) : Nat → Nat
| 0 => 1
| n+1 => (k+n+1)*rising k n

theorem factorialBudget (k n : Nat) : ∀m,k+n≤m → rising k n ≤ m^n := by
 induction n with
 | zero => intro m hm; simp [rising]
 | succ n ih =>
   intro m hm
   have hkn:k+n+1≤m := by omega
   have hprev:=ih m (by omega)
   simp only [rising,Nat.pow_succ]
   simpa [Nat.mul_comm] using Nat.mul_le_mul hkn hprev

theorem cubicRescaling (r : Rat) (positive : 0<r) (small : r≤1) :
  0<r^2 ∧ r^3≤r^2 := by
 have hh:=Rat.mul_pos positive positive
 have h:=Rat.mul_nonneg (show 0≤1-r by grind) (show 0≤r*r by grind)
 grind

theorem thresholdPower (s B M c : Rat) (hc : 0<c)
    (growth : (B+M)/c < s) : B-c*s < -M := by
 have h0 : c≠0 := by grind
 have he : c*((B+M)/c)=B+M := by grind
 have hq := Rat.mul_pos hc (show 0<s-(B+M)/c by grind)
 grind

end LQG.Continuum.EPRLAnalyticCutWindow
