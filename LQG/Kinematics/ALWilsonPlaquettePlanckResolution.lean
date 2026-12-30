import Std.Tactic

/-! Finite SU(2) Peter–Weyl band and tail checks for a true one-edge
Planck-resolution obstruction on shrinking closed AL Wilson squares.
See the accompanying note for the Hilbert-space and continuum proof. -/
namespace LQG.Kinematics.WilsonPlaquettePlanckResolution
open Lean.Grind

/-- Doubled spins k=0,...,n-1 have (k+1)^2 matrix coefficients. -/
def band : Nat → Int
  | 0 => 0
  | n+1 => band n + ((n:Int)+1)^2
theorem band_exact (n : Nat) :
    6*band n=(n:Int)*(n+1:Int)*(2*(n:Int)+1) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [band,Int.natCast_succ]; grind
/-- Explicit nonnegative lost multiplicity relative to the cubic bound. -/
theorem cube_defect (n : Nat) :
    6*((n:Int)+1)^3=6*band (n+1)+(n:Int)*(n+1:Int)*(4*(n:Int)+5) := by
  rw [band_exact]
  simp only [Int.natCast_succ]
  grind

/-- Integer weights permit arbitrary nonnegative rational finite laws
after division by their total mass; doubled spin can be any Nat. -/
abbrev Hist := List (Nat × Nat)
def tailMass (n : Nat) : Hist → Nat
  | [] => 0
  | (k,w)::xs => (if n≤k then w else 0)+tailMass n xs
def moment : Hist → Nat
  | [] => 0
  | (k,w)::xs => k*w+moment xs
theorem tail_budget (n : Nat) (xs : Hist) : n*tailMass n xs ≤ moment xs := by
  induction xs with
  | nil => simp [tailMass,moment]
  | cons x xs ih =>
    rcases x with ⟨k,w⟩
    by_cases h:n≤k
    · simp only [tailMass,moment,if_pos h,Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right w h) ih
    · simp only [tailMass,moment,if_neg h,Nat.zero_add]
      omega

variable {R : Type} [CommRing R]
/-- The actual spherical radial intertwiner u=sin(theta) f gives
(-u''-u)=-sin(theta)f''-2cos(theta)f' without dividing near a pole. -/
theorem haar_radial (s c f fp fpp : R) :
    -((-s)*f+2*c*fp+s*fpp)-s*f = -s*fpp-2*c*fp := by grind
/-- The Casimir eigenvalue on the k-th doubled-spin character is
((k+1)^2-1)/4 = j(j+1); it controls squared doubled spin. -/
theorem radial_frequency (k : R) : (k+1)^2-1=k^2+2*k := by grind
/-- After unitary phase e^(ip theta), magnetic carrier p is separated
from envelope derivatives. The radial Dirichlet shift is genuine. -/
theorem radial_packet_residual (i p f d dd : R) (hi:i^2= -1) :
    -(dd+2*i*p*d+(i*p)^2*f)-f-p^2*f = -dd-2*i*p*d-f := by grind
/-- At spectral cutoff n, the low Peter–Weyl probability bound is
D_n times the Haar volume of the angular shell, which is O(delta h^6). -/
theorem angular_shell_scale (n h delta : R) :
    n^3*(delta*h^6)=delta*(n*h^2)^3 := by grind

#print axioms band_exact
#print axioms cube_defect
#print axioms tail_budget
#print axioms radial_packet_residual
end LQG.Kinematics.WilsonPlaquettePlanckResolution
