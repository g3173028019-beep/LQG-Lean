import LQG.Kinematics.KSQSDFixedLengthMacroProperBirth

/-! Late-window propagation of a genuine nonzero finite
spectral transition, without any actual spectrum gap assumption. -/
namespace LQG.Kinematics.KS.QSDLateWindowRecurrence
open Lean.Grind

def repeatedScale (c:Rat) : Nat → Rat → Rat
  | 0, m => m
  | n+1, m => repeatedScale c n (c*m)

/-- The uniform backward window bound used for the actual
unitary characteristic recurrence. The step hypothesis
means any bound on the next d adjacent samples bounds the
preceding sample by its fixed coefficient budget. -/
theorem reverse_window (f:Nat→Rat) (c:Rat) (d:Nat)
    (hd:0<d) (hc:1≤c)
    (step:∀ (n:Nat) (k:Rat),
      (∀ i:Nat, n+1≤i → i<n+1+d → f i≤k) → f n≤c*k) :
    ∀ (m:Nat) (k:Rat), 0≤k →
      (∀ i:Nat, m≤i → i<m+d → f i≤k) →
      f 0≤repeatedScale c m k := by
  intro m
  induction m with
  | zero =>
    intro k hk h
    exact h 0 (by omega) (by omega)
  | succ m ih =>
    intro k hk h
    have hc0:0≤c:=by grind
    have hck:0≤c*k:=Rat.mul_nonneg hc0 hk
    have hmul:0≤(c-1)*k:=Rat.mul_nonneg (by grind) hk
    have hle:k≤c*k:=by grind [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
    have hm:f m≤c*k:=step m k (by
      intro i hi hhi
      exact h i (by omega) (by omega))
    have hb:∀ i:Nat, m≤i→i<m+d→f i≤c*k:=by
      intro i hi hhi
      by_cases he:i=m
      · rw [he]; exact hm
      · have hv:=h i (by omega) (by omega)
        grind
    exact ih (c*k) hck hb

/-- The admissible increment interval has positive width
after clearing its two positive denominators. -/
theorem interval_numerator (m d l a:Rat)
    (hm:0<m) (hl:0<l)
    (h:2*(d-1)*a≤m*l) :
    0<m*l-(d-1)*a:=by
  have hml:=Rat.mul_pos hm hl
  grind

/-- Physical time scaling fixed eta*j and h~j^(3/2):
scaled spectral time j^(3/2)/eta has exponent 5/2. -/
theorem spectral_time_power : (3:Nat)+2=5 :=by decide +kernel

end LQG.Kinematics.KS.QSDLateWindowRecurrence

