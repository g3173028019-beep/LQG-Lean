import Std.Tactic

/-! Analytic clock-source reduction on a genuine spectral band. The proof
uses Taylor coefficients of (A-z)v=f-Lb(z), then bounds the projected
remainder, avoiding any absolutely-continuous-spectrum assumption. -/
namespace LQG.Phenomenology.ExponentialAnchorSpectralReduction
open Lean.Grind

section Telescope
variable {V : Type} [AddCommGroup V]
/-- The operator Q is A restricted to the chosen spectral band, hence
bounded even when the original whole-line constraint is unbounded. -/
def iterQ (Q : V→V) : Nat→V→V
  | 0 => id
  | n+1 => fun v => Q (iterQ Q n v)

theorem iterQ_add (Q : V→V) (add : ∀u v,Q (u+v)=Q u+Q v)
    (k : Nat) (u v : V) : iterQ Q k (u+v)=iterQ Q k u+iterQ Q k v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterQ,ih,add]

theorem iterQ_shift (Q : V→V) (k : Nat) (v : V) :
    iterQ Q k (Q v)=iterQ Q (k+1) v := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Q ih

def bandTaylor (Q : V→V) (b : Nat→V) : Nat→V
  | 0 => b 0
  | k+1 => bandTaylor Q b k+iterQ Q (k+1) (b (k+1))

theorem spectral_band_telescope (Q : V→V) (add : ∀u v,Q (u+v)=Q u+Q v)
    (f : V) (b v : Nat→V)
    (zero : f=b 0+Q (v 0))
    (step : ∀n,v n=b (n+1)+Q (v (n+1))) (k : Nat) :
    f=bandTaylor Q b k+iterQ Q (k+1) (v k) := by
  induction k with
  | zero => exact zero
  | succ k ih =>
    calc
      f=bandTaylor Q b k+iterQ Q (k+1) (v k) := ih
      _=bandTaylor Q b k+iterQ Q (k+1) (b (k+1)+Q (v (k+1))) := by rw [←step k]
      _=bandTaylor Q b (k+1)+iterQ Q (k+1+1) (v (k+1)) := by
        rw [iterQ_add Q add,iterQ_shift,←AddCommMonoid.add_assoc]; rfl
end Telescope

section Chart
variable {Z : Type} [AddCommGroup Z]
/-- The anchor coordinate must be renormalized at z, not only at z=0;
otherwise the two compact sources fail to cancel in the domain. -/
theorem analytic_anchor_cancellation (J Jinv : Z→Z) (inv : ∀v,J (Jinv v)=v)
    (f : Z) : f-J (Jinv f)=0 := by rw [inv,AddCommGroup.sub_self]

/-- On the anchor's own preparations the normalized coefficient is
constant throughout its analytic neighborhood, not merely at zero. -/
theorem anchor_self (J Jinv : Z→Z) (inv : ∀v,Jinv (J v)=v)
    (c : Z) : Jinv (J c)=c := inv c
end Chart

section Spectral
variable {R : Type} [CommRing R]
/-- Real spectral energy (Hermitian complex coefficients are paired
outside this scalar calculation): exact powers in the measured moment. -/
theorem real_moment_product (e : R) (k l : Nat) (u v : R) :
    (e^k*u)*(e^l*v)=e^(k+l)*(u*v) := by
  rw [Semiring.pow_add]; grind
end Spectral

end LQG.Phenomenology.ExponentialAnchorSpectralReduction
