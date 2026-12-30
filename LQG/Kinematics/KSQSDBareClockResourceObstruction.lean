import LQG.Kinematics.KSQSDInfiniteRateReadout

/-! A moving-carrier bandwidth obstruction cannot be deduced just from
a high-frequency tail: prove the centred two-copy identity, its fourth-
moment envelope and the two-sign mass arithmetic used on the real
finite-depth bare-source spectral moments. -/
namespace LQG.Kinematics.KSQSDBareClockResourceObstruction
open Lean.Grind

def ave : List (Rat×Rat) → (Rat→Rat) → Rat
  | [], _ => 0
  | (x,w)::s, f => w*f x+ave s f

theorem one_shift (s : List (Rat×Rat)) (x : Rat) :
    ave s (fun y => (x-y)^2) =
    x^2*ave s (fun _ => 1)-2*x*ave s id+ave s (fun y => y^2) := by
  induction s with
  | nil => simp [ave]; grind
  | cons z s ih =>
    obtain ⟨y,w⟩:=z
    simp only [ave,id_eq]
    grind

theorem two_samples (s t : List (Rat×Rat)) :
    ave s (fun x => ave t (fun y => (x-y)^2)) =
    ave s (fun x => x^2)*ave t (fun _ => 1)-2*ave s id*ave t id
      +ave s (fun _ => 1)*ave t (fun y => y^2) := by
  induction s with
  | nil => simp [ave]; grind
  | cons z s ih =>
    obtain ⟨x,w⟩:=z
    simp only [ave,id_eq]
    rw [one_shift t x,ih]
    grind

theorem difference_variance (s : List (Rat×Rat)) (h : ave s (fun _ => 1)=1) :
    ave s (fun x => ave s (fun y => (x-y)^2)) =
      2*(ave s (fun x => x^2)-(ave s id)^2) := by
  rw [two_samples s s,h]
  grind

/-- Sharp universal pointwise fourth-power constant, using a
nonnegative factorization rather than sign assumptions on the label. -/
theorem fourth_diff (x y : Rat) : (x-y)^4≤8*(x^4+y^4) := by
  have h1:=OrderedRing.sq_nonneg (a:=x+y)
  have h2:=OrderedRing.sq_nonneg (a:=x-y)
  have h3:=OrderedRing.sq_nonneg (a:=x)
  have h4:=OrderedRing.sq_nonneg (a:=y)
  have hp:=OrderedRing.mul_nonneg h1
    (show 0≤5*(x-y)^2+2*(x^2+y^2) by grind)
  grind

/-- From nonzero mean absolute value and a much smaller signed mean,
neither frequency sign can absorb the whole original bare mass. -/
theorem opposite_weights (pos neg u : Rat)
    (ha : 2*u≤pos+neg) (hm : -u≤pos-neg ∧ pos-neg≤u) :
    u/2≤pos ∧ u/2≤neg := by grind

#print axioms difference_variance
#print axioms fourth_diff
#print axioms opposite_weights
end LQG.Kinematics.KSQSDBareClockResourceObstruction
