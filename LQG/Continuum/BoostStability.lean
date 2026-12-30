import LQG.Continuum.CasimirSeven
import LQG.Continuum.Response
import LQG.Continuum.BoostSite

/-! A finite-cutoff comparison of two distinct diagnostics in Han (2612.40411v1):
the exact vanishing of the central face weight and strict positivity of the
local boost Hessian with hyperbolic measure are independent requirements. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.BoostStability
open HanFace CasimirSeven BoostSite

def siteObservable {A : ℕ} (n : Occupation A) : ℝ :=
  ∑ i : Fin A, ((n i).val : ℝ) * ((i.val : ℝ)+3)

private theorem obs_lone (j : Fin 8) : siteObservable (lone j) = (j.val : ℝ)*3 := by
  unfold siteObservable
  rw [Finset.sum_eq_single 0]
  · simp [lone]
  · intro i _ hi; simp [lone,hi]
  · simp

private theorem wt_lone (l : ℝ) (j : Fin 8) :
    weight l (lone j) = (4*l)^j.val := by
  unfold weight
  rw [Finset.prod_eq_single 0]
  · simp [lone]; ring
  · intro i _ hi; simp [lone,hi]
  · simp

theorem mean_site_cap7 (l : ℝ) :
    mean l 7 siteObservable = (12*l+96*l^2)/(4*l+16*l^2) := by
  have hne : lone 1 ≠ lone 2 := by
    intro h
    have hh := congrFun h 0
    norm_num [lone] at hh
  simp only [mean,moment,cutoff_partition,actual_states, Finset.sum_insert
    (show lone 1 ∉ ({lone 2} : Finset (Occupation 7)) by simpa using hne),
    Finset.sum_singleton, obs_lone, wt_lone]
  norm_num
  congr 1 <;> ring

/-- Sharp, iff condition for strict positivity at the *actual* central-balance
point of cap seven. This does not claim the finite stack measure diverges. -/
theorem balanced_boost_iff (g : ℝ) :
    (∀ u p m, 0 < mass u p m → 0 < effectiveQ g (mean (1/4) 7 siteObservable) u p m) ↔
      4*Real.sqrt 10-11 < 27*g^2 := by
  have hv : mean (1/4) 7 siteObservable = 9/2 := by rw [mean_site_cap7]; norm_num
  rw [hv,coercive_iff g (9/2) (by norm_num)]
  unfold gap
  have hh : (Real.sqrt 10)^2=10 := Real.sq_sqrt (by norm_num)
  have hpos : 0<4+Real.sqrt 10 := by positivity
  have he : ((1+g^2)*(9/2)*(4-Real.sqrt 10))*(4+Real.sqrt 10) = 27*(1+g^2) := by
    linear_combination (-(1+g^2)*(9/2))*hh
  constructor
  · intro h
    have := (mul_lt_mul_iff_left₀ hpos).2 h
    rw [he] at this
    linarith
  · intro h
    apply (mul_lt_mul_iff_left₀ hpos).1
    rw [he]
    linarith

/-- At g=1/5 the same centrally balanced finite weight actually has a *negative*
pinned boost direction, not merely a failed proof of positivity. -/
theorem balanced_negative_example :
    ∃ u p m, 0<mass u p m ∧ effectiveQ (1/5) (mean (1/4) 7 siteObservable) u p m < 0 := by
  let u := Real.sqrt 10-2
  let t : Triple := fun _ => 1
  refine ⟨u,t,t,saturated.1,?_⟩
  have h : corners u t t = gap*mass u t t := saturated.2
  have hv : mean (1/4) 7 siteObservable = 9/2 := by rw [mean_site_cap7]; norm_num
  have hs : (Real.sqrt 10)^2 = 10 := Real.sq_sqrt (by norm_num)
  have hp : 3.15 < Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg 10]
  have hcoef : ((1+(1/5:ℝ)^2)*(9/2)/12)*gap-1/3 < 0 := by unfold gap; linarith
  unfold effectiveQ
  rw [hv,h]
  have hneg := mul_neg_of_neg_of_pos hcoef (show 0<mass u t t from saturated.1)
  linarith

#print axioms mean_site_cap7
#print axioms balanced_boost_iff
#print axioms balanced_negative_example
end LQG.Continuum.BoostStability
