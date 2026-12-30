import Std.Tactic

/-! Exact all-isospin parity and the commutator loop used to compare
a smooth independent SU(2) Weyl sector against the finite-vertex Gauss lift. -/
namespace LQG.Kinematics.KS.ChiralGaussLoop
open Lean.Grind

/-- Unit-instanton four-dimensional Dirac index, n=twice isospin. -/
def dynkin (n : Nat) : Nat := n*(n+1)*(n+2)/6

theorem index_stride (n : Nat) :
    dynkin (n+4) = dynkin n + 2*(n^2+6*n+10) := by
  change ((n+4)*(n+5)*(n+6))/6 =
    n*(n+1)*(n+2)/6+2*(n^2+6*n+10)
  have h : (n+4)*(n+5)*(n+6) =
    n*(n+1)*(n+2)+12*(n^2+6*n+10) := by grind
  rw [h]
  omega

theorem isospin_parity (n : Nat) :
    dynkin n % 2 = if n % 4 = 1 then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k+4 =>
      have h := ih k (by omega)
      rw [index_stride]
      split at h <;> split <;> omega

def indices : List Nat → Nat
  | [] => 0
  | n::xs => dynkin n + indices xs

def anomalousMultiplets : List Nat → Nat
  | [] => 0
  | n::xs => (if n%4 = 1 then 1 else 0) + anomalousMultiplets xs

theorem matter_content (xs : List Nat) :
    indices xs % 2 = anomalousMultiplets xs % 2 := by
  induction xs with
  | nil => decide
  | cons n xs ih =>
    simp only [indices, anomalousMultiplets]
    have h := isospin_parity n
    split at h <;> split <;> omega

variable {R : Type} [CommRing R]
/-- For g(q,t)=q h q⁻¹ h⁻¹, h=c+s k, q=w+x i+y j+z k.
Twice the transverse norm of q is 1 minus the third Hopf component. -/
theorem based_loop_character (c s w x y z : R)
    (ht : c^2+s^2=1) (hq : w^2+x^2+y^2+z^2=1) :
    1-(c^2+s^2*(w^2-x^2-y^2+z^2))=2*s^2*(x^2+y^2) := by grind

end LQG.Kinematics.KS.ChiralGaussLoop
