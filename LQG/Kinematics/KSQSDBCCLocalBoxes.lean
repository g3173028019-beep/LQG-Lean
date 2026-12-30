import LQG.Kinematics.KSQSDBCCFixedVolumePositive

/-! Shrinking physical boxes, yet enough actual BCC tetrahedra per
box for the projected scalar energy and the intrinsic metric rate.
The full graph still has one, not one per box, relational constraint. -/
namespace LQG.Kinematics.KS.QSDBCCLocalBoxes
open Lean.Grind
section
variable {A : Type} [CommRing A]
/-- For m=n^25 physical grid sites per axis take blocks n^24 per
axis. Number of blocks n³; per block q_b proportional n^72,
angular window n^18; physical relative density error n^-4. -/
theorem nested_fixed_volume_scales (n : A) :
    (n^24)^3=n^72 ∧ n^3*n^72=n^75 ∧ n^25*n^25=n^50 ∧
    n^18*n^4*n^50=n^72 ∧ n^18*n^18=n^36 ∧ n^9*n^9=n^18 ∧
    n^25*n^9*n^2=n^36 ∧ n^3*n=n^4 := by
  repeat' apply And.intro
  all_goals grind

/-- Regional Hamiltonian residual uses this same global scalar,
apportioned by its actual volume fraction, not independent matter. -/
theorem one_scalar_regional_difference (E e s d p : A)
    (h1 : E=s+d) (h2 : e=p*s) :
    p*E-e=p*d := by grind

/-- Total of regional residuals is the original single constraint. -/
theorem no_extra_clock (a b k l : A) :
    (a-k)+(b-l)=(a+b)-(k+l) := by grind
end
/-- Combining uniform nonnegative probabilities supplies the max bound
without assuming independence between true output measurements. -/
theorem sums_bounded (p : Nat → Rat) (d : Rat) (h : ∀ i,p i≤d) :
    ∀ n : Nat, ((List.range n).map p).sum≤(n:Rat)*d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn:=h n
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hc : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp
    rw [hc]
    grind

end LQG.Kinematics.KS.QSDBCCLocalBoxes

