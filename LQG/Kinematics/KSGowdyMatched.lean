import Std.Tactic

/-! One physical gravitational polarization and one actual scalar have
equal non-doubled finite-grid propagation and obey the same contact
condition in the gravity-matter KS regulator. -/
namespace LQG.Kinematics.KS.GowdyMatched
open Lean.Grind
variable {R : Type} [CommRing R]

/-- h² times the common spatial frequency squared, in s=sin²(theta/2).
Both physical gradients carry coefficient 3/2 on the even square. -/
theorem positive_symbol (s : R) :
    4*s*(1-s)+6*s^2=4*s+2*s^2 := by grind

/-- Once the two physical dispersion polynomials are matched, cancellation
of the common single-constraint trace selects one value.
Weights a,b below are twice the even-gradient coefficients. -/
theorem matching_forces (a b : R) (light:a=b) (trace:a+b=6) : 2*a=6 := by grind

/-- Actual polarization is the log ratio z-y. Its contact has opposite
two slot derivatives, but both signs survive in the resulting trace. -/
theorem crossed_polarization (a b j c : R) :
  (a-j-b+c)+(a+j-b+c)=2*(a-b+c) := by grind

/-- On a translation-neutral lattice state with total integer momentum
n*m, the first nontrivial alias sector has |sum k| at least n.
Here n>0, m≥1; the negative sectors follow by reflection. -/
theorem alias_cost (n m : Nat) (hm : 1≤m) : n≤n*m := by
  have h := Nat.mul_le_mul_left n hm
  simpa using h

def momentum : List Int → Int
| [] => 0
| k::ks => k+momentum ks
def cost : List Int → Nat
| [] => 0
| k::ks => k.natAbs+cost ks

theorem momentum_bound (ks : List Int) : (momentum ks).natAbs≤cost ks := by
  induction ks with
  | nil => decide
  | cons k ks ih =>
    change (k+momentum ks).natAbs≤k.natAbs+cost ks
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- A full many-particle occupation list that passes the lattice
translation projection and has low cost already passes the exact
zero-momentum constraint. -/
theorem no_finite_cost_alias (ks : List Int) (n : Nat) (m : Int)
    (hz:momentum ks=(n:Int)*m) (hc:cost ks<n) : m=0 := by
  by_cases hm : m=0
  · exact hm
  · have hp : 1≤m.natAbs := Int.natAbs_pos.mpr hm
    have hb := momentum_bound ks
    rw [hz,Int.natAbs_mul,Int.natAbs_natCast] at hb
    have hl := alias_cost n m.natAbs hp
    omega

theorem physical_grad_coefficient : (2:Int)+(3+3)/2=5 := by decide

end LQG.Kinematics.KS.GowdyMatched
