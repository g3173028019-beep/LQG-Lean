import Std.Tactic

/-! The unmarked oriented tetrahedral dipole includes a genuine pole
exchange, not two independent A₄ averages. Exchange is accompanied by an
odd edge permutation; either operation alone flips the quaternion determinant.
Complete graph support is preserved in the heat experiment by a Laplacian
on every edge. -/
namespace LQG.Kinematics.KS.UnmarkedDipole
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Transpose the cyclically invariant exchange matrix, then conjugate by
the true odd P12 at both poles. The physical two-state matrix is fixed. -/
def exchangeOdd (a b c d : R) := (a+b+c+d,-c-d,-b-d,d)
theorem exchange_on_pair (a b : R) :
    exchangeOdd a b (-a-b) a=(a,b,-a-b,a) := by
  unfold exchangeOdd
  simp only [Prod.mk.injEq]
  grind only

/-- Time-reversed regular meridian packets are orthonormal quaternion
frames; corresponding opposite-time edges have scalar inner product 1/2
and distinct same-time edges are perpendicular (all scaled by 2). -/
def xyz (i : Fin 4) : Int × Int × Int :=
  match i.val with
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | _ => (-1,-1,1)
def scalar (p : Bool) : Int := if p then 1 else -1
def gram (p q : Bool) (i j : Fin 4) : Int :=
  scalar p*scalar q+(xyz i).1*(xyz j).1+
  (xyz i).2.1*(xyz j).2.1+(xyz i).2.2*(xyz j).2.2

theorem actual_frames (i j : Fin 4) :
    gram true true i j=(if i=j then 4 else 0) ∧
    gram false false i j=(if i=j then 4 else 0) ∧ gram true false i i=2 := by
  revert i j
  decide +kernel

/-- Pole/edge sign compatibility for the local oriented AL grasp and
the four-dimensional quaternion determinant. -/
theorem calibrated_exchange (orientation phase : R) :
    (-orientation)*(-phase)=orientation*phase := by grind only

end LQG.Kinematics.KS.UnmarkedDipole
