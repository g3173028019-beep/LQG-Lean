import Std.Tactic

/-! Finite-clock joining and causal source readout of the original
negative-exponential constraint.  The position and momentum jumps are
independent distributions; the signs below use a conjugate-first pairing.
The companion proof treats all coupled volume channels, not diagonal
independent time equations. -/
namespace LQG.Phenomenology.ExponentialClockJoiningAndControl
open Lean.Grind

section Join
variable {T X F : Type} [AddCommGroup X]
/-- M is the actual invertible zero scattering-to-Cauchy map at the cut.
K is the forced strict Cauchy correction. We do not impose a restriction
on the Cauchy data coming from the left. -/
def joined (inv : X → T) (cor : F → X) (left : X) (f : F) : T :=
  inv (left-cor f)

theorem unique_clock_join (m : T→X) (inv : X→T)
    (m_inv : ∀x,m (inv x)=x) (inv_m : ∀t,inv (m t)=t)
    (cor : F→X) (left : X) (f : F) :
    (m (joined inv cor left f)+cor f=left) ∧
    (∀h,m h+cor f=left→h=joined inv cor left f) := by
  constructor
  · unfold joined; rw [m_inv, AddCommGroup.sub_add_cancel]
  · intro h hw
    have e : left-cor f=m h := by rw [←hw, AddCommGroup.add_sub_cancel]
    unfold joined; rw [e,inv_m]
end Join

section Multipliers
variable {R : Type} [CommRing R]
/-- Independent test jets isolate both the δ and δ' terms of −∂². -/
theorem no_surface_source (q p : R) :
    (∀v v' : R, q*v'-p*v=0) ↔ q=0 ∧ p=0 := by
  constructor
  · intro hyp
    have h := hyp 0 1
    have k := hyp 1 0
    constructor <;> grind
  · intro ⟨h,k⟩ v v'; rw [h,k]; grind

structure C2 (R : Type) where
  re : R
  im : R

def rr (u v : C2 R) := u.re*v.re+u.im*v.im
def ii (u v : C2 R) := u.re*v.im-u.im*v.re
def cost (u : C2 R) := rr u u
/-- Dual source p equals -2iaD r₊, +2iaD r₋. Here w=a d n,
s=+1 is the plus sign, s=-1 is the minus sign. -/
def dualSource (w s : R) (r : C2 R) : C2 R :=
  ⟨2*s*w*r.im,-2*s*w*r.re⟩

theorem outgoing_current (w : R) (rplus rminus hplus hminus : C2 R) :
    rr (dualSource w 1 rplus) hplus + rr (dualSource w (-1) rminus) hminus =
        -2*w*(ii rplus hplus-ii rminus hminus) ∧
    ii (dualSource w 1 rplus) hplus + ii (dualSource w (-1) rminus) hminus =
        2*w*(rr rplus hplus-rr rminus hminus) := by
  unfold rr ii dualSource
  constructor <;> grind

theorem both_sign_preparation_energy (w : R) (rplus rminus : C2 R) :
    cost (dualSource w 1 rplus)+cost (dualSource w (-1) rminus)=
    4*w^2*(cost rplus+cost rminus) := by
  unfold cost rr dualSource; grind

/-- Genuine position-window Gram is the difference of two tail Grams;
a multiplicative original τ-window has the stated leading coefficient.
Here g=T a G_T, h=RT a G_RT, err at the first edge and f at the second. -/
theorem window_tail_difference (ratio g h err f : R)
    (first : g=1+err) (second : h=1+f) :
    ratio*g-h=(ratio-1)+(ratio*err-f) := by grind

/-- Distinct right-source norm residual lives orthogonally to the unique
minimum source; this is the finite Hermitian Pythagoras used by the
arbitrary-trace minimum problem, not an empirical cost fit. -/
theorem optimal_source (w v : C2 R) (orth : rr w v=0) :
    cost (⟨w.re+v.re,w.im+v.im⟩ : C2 R)=cost w+cost v := by
  unfold cost rr at *; grind

end Multipliers
end LQG.Phenomenology.ExponentialClockJoiningAndControl
