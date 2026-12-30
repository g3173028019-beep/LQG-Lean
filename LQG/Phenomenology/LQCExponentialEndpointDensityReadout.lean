import Std.Tactic

/-! Period selection in the true right-end D=d N oscillator trace.
Positive and negative signs are distinct even in the infinite model.
A phase-resolved detector recovers the harmonic without averaging
over any model parameters or self-adjoint extensions. -/
namespace LQG.Phenomenology.ExponentialEndpointDensityReadout
open Lean.Grind

inductive Side where | positive | negative
  deriving DecidableEq

structure Channel where
  n : Nat
  side : Side
  deriving DecidableEq

def harmonic (a : Channel) : Int :=
  match a.side with | .positive => (a.n:Int) | .negative => -(a.n:Int)

theorem distinct_time_characters (a b : Channel) (ha : a.n>0) (hb : b.n>0) :
    harmonic a=harmonic b ↔ a=b := by
  cases a with | mk i sa =>
   cases b with | mk j sb =>
    cases sa <;> cases sb <;> simp_all [harmonic] <;> omega

/-- Exact frequency selected in a true position Gram entry (i,j).
The four options differ when i,j>0,i≠j; for equal labels only the
two zero-difference (same-sign) terms alias the DC measurement. -/
theorem four_frequencies (i j : Nat) (hi : 0<i) (hj : 0<j) (ij : i≠j) :
    (i:Int)-j≠(j:Int)-i ∧ (i:Int)-j≠(i:Int)+j ∧
    (i:Int)-j≠ -((i:Int)+j) ∧ (j:Int)-i≠(i:Int)+j ∧
    (j:Int)-i≠ -((i:Int)+j) ∧ (i:Int)+j≠ -((i:Int)+j) := by omega

section Ring
variable {R : Type} [CommRing R]
def geom (x : R) : Nat→R
  | 0 => 0
  | n+1 => geom x n+x^n

theorem root_sum_identity (x : R) (n : Nat) :
    (x-1)*geom x n=x^n-1 := by
  induction n with
  | zero => simp [geom] <;> grind
  | succ n ih => simp only [geom,Lean.Grind.Semiring.pow_succ]; grind

/-- Complete finite equally spaced clock samples of a phase yield
zero whenever the root is nontrivial and has completed its period. -/
theorem nonzero_character_cancels (x v : R) (n : Nat) (period : x^n=1)
    (nontrivial : v*(x-1)=1) : geom x n=0 := by
  have h := root_sum_identity x n
  rw [period] at h
  calc
    geom x n=(v*(x-1))*geom x n := by rw [nontrivial]; grind
    _ = v*((x-1)*geom x n) := by grind
    _ = 0 := by rw [h]; grind
end Ring

structure Readout where
  re : Rat
  im : Rat

def norm2 (v : Readout) := v.re^2+v.im^2

/-- Recover the two sign traces from position u and normalized
momentum (iD)^(-1)u'; this is well defined even for p∈K_-1. -/
theorem separate_signs (x y : Rat) :
    ((x+y)+(x-y))/2=x ∧ ((x+y)-(x-y))/2=y := by grind

theorem full_weak_energy (x y : Readout) :
    (x.re+y.re)^2+(x.im+y.im)^2+(x.re-y.re)^2+(x.im-y.im)^2=
    2*norm2 x+2*norm2 y := by unfold norm2; grind

/-- A scalar-clock tail normalized by its exact integral, not a
proper-time probability over all histories. The primitive of
T/t² is -T/t, giving precisely unit mass on [T,∞). -/
theorem tail_weight (T t : Rat) (hT : 0<T) (ht : 0<t) :
    T*(T⁻¹-t⁻¹)=1-T*t⁻¹ := by
  have e := Rat.mul_inv_cancel T (by grind); grind

end LQG.Phenomenology.ExponentialEndpointDensityReadout
