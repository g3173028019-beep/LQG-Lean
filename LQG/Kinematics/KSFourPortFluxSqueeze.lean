import Std.Tactic

/-! Four-valent Gauss intertwiners: exact reduced transition strength
for the two measured, oriented flux differences, and the limiting
physical two-sided pulse amplitudes. -/
namespace LQG.Kinematics.KS.FourPortFluxSqueeze
open Lean.Grind

def weight (d J : Int) := J*((d+1)^2-J^2)

/-- Same-pair DD sum rule across the two spin channels: the full
spin-orbit trace, not a guessed large-j ladder. -/
theorem pair_sum_rule (d J : Int) :
    weight d J+weight d (J+1)=(2*J+1)*(d*(d+2)-J*(J+1)) := by
  simp only [weight]
  grind only

theorem unique_reduced_strength (d : Nat) (s : Nat → Int)
    (h0 : s 0=0)
    (hr : ∀ j : Nat, j≤d →
      s j+s (j+1)=(2*(j:Int)+1)*((d:Int)*((d:Int)+2)-(j:Int)*((j:Int)+1)))
    (J : Nat) (hj : J≤d+1) : s J=weight (d:Int) (J:Int) := by
  induction J with
  | zero => simp [h0,weight]
  | succ j ih =>
    have hh := hr j (by omega)
    have h1 := ih (by omega)
    have hw := pair_sum_rule (d:Int) (j:Int)
    simp only [Int.natCast_succ]
    omega

theorem top_factor (d n : Int) :
    weight d (d-n)=(d-n)*(n+1)*(2*d+1-n) := by
  simp only [weight]
  grind only

/-- Two measured squared fluxes coincide on Gauss and yield this
readout in the near-maximal resultant channel J=d−n. -/
theorem diagonal_signal (d n : Int) :
    d*(d+2)-(d-n)*(d-n+1)=d+2*d*n+n-n^2 := by grind only

/-- Exact squared Jacobi entries at physical spins j=1/2 and j=1,
normalized as K=F_x dot F_y/j and ordered from maximal resultant. -/
theorem finite_physical_entries :
    ((3:Rat)^2/(4*(4-1))=3/4) ∧
    ((10:Rat)^2/(4*4*(16-1))=5/12) ∧
    ((8:Rat)^2/(4*4*(4-1))=4/3) := by decide +kernel

variable {R : Type} [CommRing R]
def geom (u : R) : Nat → R
  | 0 => 0
  | n+1 => geom u n+(1-u)*u^n

theorem finite_probability (u : R) (n : Nat) : geom u n=1-u^n := by
  induction n with
  | zero => simp [geom,Semiring.pow_zero] <;> grind
  | succ n ih =>
    simp only [geom,ih,Semiring.pow_succ]
    grind only

/-- The actual squeezed amplitude recurrence after removing (-i)^n:
u'= (1-u²)/2 and a'/a=-u/2 give n and n+1, not square roots. -/
theorem squeeze_recursion (a u y n : R) :
    -u*a*(y*u)+(n+1)*a*y*(1-u^2)=(n+1)*a*y-(n+2)*a*y*u^2 := by grind only

end LQG.Kinematics.KS.FourPortFluxSqueeze
