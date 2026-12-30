import LQG.Canonical.ChangingSpinRateReduction
import LQG.Canonical.ChangingSpinPhysicalUV
/-! The true graph hopping is unbounded as spin grows. Its growth along
finite paths nevertheless permits an analytic envelope for the moment
which governs the UV truncation error. No bounded-operator hypothesis
and no empirical cutoff fit. -/
namespace LQG.Canonical.ShellRates
open Lean.Grind Std
private theorem child_height (s:Nat) (b:Bool):max 2 (next s b)≤max 2 s+1:=by
  cases b <;>simp [next] <;>omega

theorem sum_bound (s k:Nat) (h:s≤k) :
    4*(rate s true+rate s false)≤((k:Rat)+2)^2 := by
  rw [local_total]
  have q:(0:Rat)≤(s:Rat):=Rat.natCast_nonneg
  have p:(s:Rat)≤(k:Rat):=Rat.natCast_le_natCast.mpr h
  have k0:(0:Rat)≤(k:Rat):=Rat.natCast_nonneg
  split
  · have z:=Rat.mul_nonneg k0 k0;grind
  · have z:=Rat.div_mul_cancel (a:=(s:Rat)*((s:Rat)+2)) (by decide : (4:Rat)≠0)
    have f:=Rat.mul_nonneg (show 0≤(k:Rat)-(s:Rat) by grind) (show 0≤(k:Rat)+(s:Rat)+2 by grind)
    grind

theorem envelope (n k s:Nat) (h:max 2 s+n ≤ k+1) :
    4^n*shell rate n s≤(((k:Rat)+2)^2)^n := by
  induction n generalizing s with
  | zero=>simp only [Rat.pow_zero,shell,Rat.mul_one];exact Rat.le_refl
  | succ n ih=>
    let L:=((k:Rat)+2)^2
    have up:=ih (next s true) (by have:=child_height s true;omega)
    have dn:=ih (next s false) (by have:=child_height s false;omega)
    have u:=Rat.mul_le_mul_of_nonneg_left up (Rat.le_of_lt (all_positive s true))
    have v:=Rat.mul_le_mul_of_nonneg_left dn (Rat.le_of_lt (all_positive s false))
    have bd:=sum_bound s k (by omega)
    have non:0≤L^n:=Rat.pow_nonneg (Rat.pow_nonneg (show 0≤(k:Rat)+2 by have h0:=(Rat.natCast_nonneg (a:=k));grind))
    have f:=Rat.mul_le_mul_of_nonneg_right bd non
    change _≤L at bd
    change _≤_*L^n at u v
    change _≤L*L^n at f
    rw [Rat.pow_succ,Rat.pow_succ,shell]
    change _≤L^n*L
    grind

/-- The diameter cost below an arbitrary ray is independent of the
physical Lorentzian parameter. At the 1/2-spin root this becomes an
exponentially small uniform spectral error whenever r≥n+3. -/
theorem bare_envelope (n:Nat) : 4^n*shell rate n 1≤(((n:Rat)+3)^2)^n := by
  have h:=envelope n (n+1) 1 (by omega)
  have e:((n+1:Nat):Rat)+2=(n:Rat)+3:=by rw [Rat.natCast_add];grind
  rwa [e] at h
#print axioms bare_envelope
end LQG.Canonical.ShellRates
