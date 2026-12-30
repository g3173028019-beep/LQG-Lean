import LQG.SpinFoam.InternalTriangleSum
import LQG.SpinFoam.DoubleGaussProjection

/-! Sharp *kinematic* range of the one internal spin, including both joints'
lower, upper and parity tests. Surviving terms need not be dynamically nonzero.
There is no regulator or limiting step for this particular foam. -/
namespace LQG.SpinFoam.Edge
open Complex Finset
open scoped BigOperators
noncomputable section

def triLow (b c d:ℕ) := max (b-c-d) (max (c-b-d) (d-b-c))
theorem allowed_var_spin (n b c d:ℕ) : fourAdmissible n b c d ↔
    (n+b+c+d)%2=0 ∧ triLow b c d≤n ∧ n≤b+c+d := by
  unfold fourAdmissible triLow;omega

def localAllowed (s:Spins) (n:ℕ) := fourAdmissible n (s 1) (s 2) (s 3)
def allowed (D:Boundary) (n:ℕ) := localAllowed (localSpins D) n ∧ localAllowed (secondSpins D) n
noncomputable instance (D:Boundary) : DecidablePred (allowed D):=Classical.decPred _

def triangleLabels (D:Boundary) : Finset ℕ := (range (outerAtZero D+1)).filter (allowed D)

theorem labels_iff (D:Boundary) (n:ℕ) : n∈triangleLabels D ↔ allowed D n := by
  simp only [triangleLabels,mem_filter,mem_range,and_iff_right_iff_imp]
  intro h
  have h0:=(allowed_var_spin ..).mp h.1
  change n<localSpins D 1+localSpins D 2+localSpins D 3+1
  omega

theorem outside_rank_support (γ:ℝ) (D:Boundary) (c n:ℕ) (uv:Directions×Directions) (h:¬allowed D n) :
    doubleValue γ (relabel D n) c uv=0 := by
  apply double_bad_zero
  simp [local_update,second_update]
  unfold allowed localAllowed at h
  tauto

theorem outside_is_zero (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) (f:ℕ→ℂ) {n:ℕ} (hn:n∉triangleLabels A) :
    triangleTerm γ A B ca cb h0 h1 f n=0 := by
  have hh (uv:Directions×Directions) : doubleValue γ (relabel A n) ca uv=0 :=
    outside_rank_support _ _ _ _ _ (mt (labels_iff A n).mpr hn)
  simp [triangleTerm,twoTetraSew,hh]

theorem sum_on_allowed (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) (f:ℕ→ℂ) :
    HasSum (triangleTerm γ A B ca cb h0 h1 f) (∑ n∈triangleLabels A,triangleTerm γ A B ca cb h0 h1 f n) :=
  hasSum_sum_of_ne_finset_zero (fun n hn=>outside_is_zero _ _ _ _ _ _ _ _ hn)

#print axioms sum_on_allowed
end
end LQG.SpinFoam.Edge
