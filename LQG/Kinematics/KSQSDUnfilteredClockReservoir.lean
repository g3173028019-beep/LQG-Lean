import Std.Tactic

/-! Finite moment and operator identities for the positive collective
scalar-clock reservoir prepared in unfiltered true old/one-arc packets.
The analytic large-q channel limits are distinguished in the companion
kinematics note from the algebra verified here. -/
namespace LQG.Kinematics.KS.QSDUnfilteredClockReservoir
open Lean.Grind

section moments
variable {R : Type} [CommRing R]

/-- Second through fourth centered moments. Zero-th moment is one
and first moment is zero in both factors. -/
structure Moments (R : Type) where
  v : R
  t : R
  k : R

/-- Product independence and the binomial theorem for the two centered
summands give this exact finite convolution of central moments. -/
def convolve (a b : Moments R) : Moments R :=
  ⟨a.v+b.v, a.t+b.t, a.k+b.k+6*a.v*b.v⟩

theorem convolve_assoc (a b c : Moments R) :
    convolve (convolve a b) c = convolve a (convolve b c) := by
  cases a <;> cases b <;> cases c
  simp only [convolve, Moments.mk.injEq]
  grind

def momentsN (a : Moments R) : Nat → Moments R
  | 0 => ⟨0,0,0⟩
  | q+1 => convolve (momentsN a q) a

/-- q times the multiplicative unit, kept independent of ring-cast
normalization across stock Lean's numeric hierarchies. -/
def copies (R : Type) [CommRing R] : Nat → R
  | 0 => 0
  | q+1 => copies R q+1

/-- The exact extensive variance, third and fourth moments; in
particular the population of the negative tail can be bounded without
a finite-dimensional spectral ansatz for the one-star operator. -/
theorem centered_sums (a : Moments R) (q : Nat) :
    (momentsN a q).v = copies R q*a.v ∧
    (momentsN a q).t = copies R q*a.t ∧
    (momentsN a q).k = copies R q*a.k+
      3*copies R q*(copies R q-1)*a.v^2 := by
  induction q with
  | zero => simp only [momentsN,copies]; grind
  | succ q ih =>
    simp only [momentsN,convolve,copies]
    grind

/-- Denominator-cleared Taylor residual of the actual inverse-square-root
slope. For y=sqrt(1+x), y-1=x/(1+y); the remainder is cubic uniformly
on every compact interval away from zero. -/
theorem inverse_root_cubic (x y : R) (hr : x=y^2-1) :
    8-8*y+4*y*x-3*y*x^2= -(y-1)^3*(3*y^2+9*y+8) := by
  rw [hr]
  grind

/-- Non-commuting probe sectors are not needed to evaluate the scalar
spectral phase; for any two actual energies its difference is exact
even when the two energies coincide. -/
theorem square_root_phase_gap (u v x y s : R)
    (hu : u^2=s+x) (hv : v^2=s+y) :
    (u-v)*(u+v)=x-y := by grind

end moments

section channel
variable {A : Type} [Ring A]

def drift (L rho : A) : A := L*rho-rho*L

/-- This is the double commutator appearing after averaging the
centered frequency jitter; it need not vanish for a coherent probe. -/
theorem gaussian_channel_term (L rho : A) :
    drift L (drift L rho) =
      L*(L*rho) - L*(rho*L) - L*(rho*L) + (rho*L)*L := by
  simp only [drift,Ring.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.right_distrib,Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]
  grind

end channel
end LQG.Kinematics.KS.QSDUnfilteredClockReservoir
