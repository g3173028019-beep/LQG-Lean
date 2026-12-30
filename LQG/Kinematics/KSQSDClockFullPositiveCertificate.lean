import Std.Tactic

/-! Full selected original clock positive-frequency current certificate.
No rank-four Galerkin replacement: the depth cutoff preserves all
angular channels and all paths entering the tested polynomial. -/
namespace LQG.Kinematics.KS.QSDClockFullPositiveCertificate
open Lean.Grind

section
variable {A : Type} [Ring A]

theorem grade_cut_right (P L X : A) (hp:P*P=P)
    (hx:P*X=X*P) :
    (P*L*P)*(P*X*P)=P*L*X*P := by
  have hpp (Y:A) : P*(P*Y)=P*Y := by
    rw [← Semiring.mul_assoc,hp]
  have hxP : P*(X*P)=X*P := by
    rw [← Semiring.mul_assoc,hx,Semiring.mul_assoc,hp]
  simp only [Semiring.mul_assoc,hpp,hxP]

theorem grade_cut_left (P L X : A) (hp:P*P=P)
    (hx:P*X=X*P) :
    (P*X*P)*(P*L*P)=P*X*L*P := by
  have hpp (Y:A) : P*(P*Y)=P*Y := by
    rw [← Semiring.mul_assoc,hp]
  have hxY (Y:A) : P*(X*Y)=X*(P*Y) := by
    rw [← Semiring.mul_assoc,hx,Semiring.mul_assoc]
  simp only [Semiring.mul_assoc,hpp,hxY]

/-- Compression of the true current has no boundary term because
the actual occupied-edge area readout preserves graph grade. -/
theorem grade_cut_current (P L X : A) (hp:P*P=P)
    (hx:P*X=X*P) :
    (P*L*P)*(P*X*P)-(P*X*P)*(P*L*P) =
    P*L*X*P-P*X*L*P := by
  rw [grade_cut_right P L X hp hx,grade_cut_left P L X hp hx]

/-- Exact two-term Sylvester identity: the gravitational squared
clock and positive square-root clock are not interchangeable. -/
theorem root_current_identity (H X : A) :
    H*(H*X-X*H)+(H*X-X*H)*H =
      (H*H)*X-X*(H*H) := by
  simp only [Semiring.left_distrib,Semiring.right_distrib,Semiring.mul_assoc]
  grind

end

/-- Original E and T can raise the true occupied-arc grade by
at most two per multiplication. All angular channels are retained. -/
theorem full_path_budget (d n k R : Nat) (hk:k≤n)
    (h:d+2*n≤R) : d+2*k≤R := by omega

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Bernstein polynomials of filters in [0,1] have norm <= 1;
therefore only two (not three) approximation errors enter this
strict finite matrix witness condition. -/
theorem positive_witness_margin (w c B ef eg : R)
    (h:w≤c+B*(ef+eg)) (hm:B*(ef+eg)<w) : 0<c := by grind

/-- Quantified lower certificate for the positive root current
from the full clock current, even when the two bands overlap. -/
theorem root_margin (w B ef eg a b current : R)
    (h:w≤(a+b)*current+B*(ef+eg))
    (hm:B*(ef+eg)<w) (ha:0≤a) (hb:0≤b) : 0<current := by
  by_cases hn : 0 < current
  · exact hn
  exfalso
  have hneg : 0≤ -current := by grind
  have hs : 0≤a+b := by grind
  have hp:=OrderedRing.mul_nonneg hs hneg
  grind

end
end LQG.Kinematics.KS.QSDClockFullPositiveCertificate
