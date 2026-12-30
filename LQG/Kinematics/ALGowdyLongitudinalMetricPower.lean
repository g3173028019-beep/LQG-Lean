import Std.Tactic

/-! Longitudinal polarized Gowdy metric constraint: the momentum-density
pair kernel projects onto the *same* chirality, while the rescaling counterterm
receives all k+m=ell. This counts the exact chiral Fock sum and checks the
harmonic identities for the opposite sector. -/
namespace LQG.Kinematics.GowdyLongitudinalMetric
open Lean.Grind

def s1 : Nat → Int
  | 0 => 0
  | n+1 => s1 n + (n+1 : Int)
def s2 : Nat → Int
  | 0 => 0
  | n+1 => s2 n + (n+1 : Int)^2
def splits (k : Int) : Nat → Int
  | 0 => 0
  | n+1 => splits k n + (n+1 : Int)*(k-(n+1 : Int))

theorem first_sum (n : Nat) : 2*s1 n=(n : Int)*(n+1 : Int) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [s1,Int.natCast_succ]; grind

theorem second_sum (n : Nat) : 6*s2 n=(n : Int)*(n+1 : Int)*(2*(n : Int)+1) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [s2,Int.natCast_succ]; grind

theorem split_moments (k : Int) (n : Nat) : splits k n=k*s1 n-s2 n := by
  induction n with
  | zero => simp [splits,s1,s2]
  | succ n ih => simp only [splits,s1,s2,ih]; grind

/-- Twice-bosonic symmetry is applied to this exact sum over ordered
positive integer splits j+(k-j)=k. -/
theorem chiral_pair_spectrum (n : Nat) :
    6*splits (n+1 : Int) n=(n+1 : Int)*((n+1 : Int)^2-1) := by
  rw [split_moments]
  have p:=first_sum n
  have q:=second_sum n
  grind

variable {R : Type} [CommRing R]

/-- Relative creation phase of pi*xi_x has opposite signs for opposite
spatial chiralities, before summing over the physical Fourier pairs. -/
theorem chiral_filter (s t : R) (hs:s^2=1) (ht:t^2=1) :
    (s+t)^2=2*(1+s*t) := by grind

theorem scalar_same (j k u v : R) (l : j*u=1) (r : (k-j)*v=1) :
    k*u*v=u+v := by grind
theorem scalar_opposite (j k u v : R) (l : j*u=1) (r : (k+j)*v=1) :
    k*u*v=u-v := by grind

/-- Integration in x rotates the real chiral creation amplitude by i.
The equal-time xi² contribution is real; both squared norms therefore
add, even though the two states may have a nonzero inner product. -/
theorem imaginary_primitive (i p q : R) (im:i^2= -1) :
    (q+i*p)*(q-i*p)=q^2+p^2 := by grind

#print axioms chiral_pair_spectrum
#print axioms chiral_filter
#print axioms scalar_same
#print axioms scalar_opposite
#print axioms imaginary_primitive
end LQG.Kinematics.GowdyLongitudinalMetric
