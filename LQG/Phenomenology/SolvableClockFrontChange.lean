import LQG.Phenomenology.SolvableClockFrontQuantile
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Exact exponentially weighted coordinate for the positive response front
The Jacobian is derived from the true all-site impulse, not from its
asymptotic shape. This permits testing singularly rescaled radial
observables whose inputs need uniform early-tail bounds. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def front (n:ℕ)(t:ℝ):ℝ:= -(2*count n)*log (rapid t)
def slope (n:ℕ)(t:ℝ):ℝ:= -(2*count n)*(drag (rapid t)/rapid t)

theorem rapid_strict:StrictMono rapid:=by
  apply strictMono_of_deriv_pos;intro t;rw [(rapid_deriv t).deriv,drag,rapid_tanh]
  exact div_pos (sub_pos.mpr (Real.tanh_sq_lt_one _)) (by norm_num)

theorem rapid_pos {t:ℝ}(ht:0<t):0<rapid t:=by simpa [rapid] using rapid_strict ht

theorem below_one (t:ℝ):rapid t<1:=by rw [rapid_tanh];exact tanh_lt_one _

theorem front_decreasing (n:ℕ):StrictAntiOn (front n) (Ioi 0):=by
  intro a ha b hb hab;unfold front;exact mul_lt_mul_of_neg_left (log_lt_log (rapid_pos ha) (rapid_strict hab)) (neg_neg_of_pos (by positivity [count_pos n]))

theorem front_pos (n:ℕ){t:ℝ}(ht:0<t):0<front n t:=mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (by norm_num) (count_pos n))) (log_neg (rapid_pos ht) (below_one t))

theorem quantile_pos (n:ℕ){v:ℝ}(hv:0<v):0<timeQ n v:=by
  let q:=exp (-inlet n v);have hq:0<q:=exp_pos _;have hx:0 < inlet n v:=div_pos hv (by positivity [count_pos n])
  have hq1:q<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  apply log_pos;change 1<(1+q)/(1-q);rw [lt_div_iff₀ (by linarith)];linarith

private theorem exp_quantile (n:ℕ){v:ℝ}(hv:0<v):exp (-timeQ n v)=(1-exp (-inlet n v))/(1+exp (-inlet n v)):=by
  have hx:0 < inlet n v:=div_pos hv (by positivity [count_pos n]);have hq:=exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [exp_neg,timeQ,exp_log (by positivity),inv_div]

theorem rapid_quantile (n:ℕ){v:ℝ}(hv:0<v):rapid (timeQ n v)=exp (-inlet n v):=by
  rw [rapid,exp_quantile n hv];let q:=exp (-inlet n v)
  change (1-(1-q)/(1+q))/(1+(1-q)/(1+q))=q
  have hq:0<q:=exp_pos _;have ha:1+q≠0:=by positivity
  field_simp [ha] <;> ring

theorem front_quantile (n:ℕ){v:ℝ}(hv:0<v):front n (timeQ n v)=v:=by
  rw [front,rapid_quantile n hv,log_exp];unfold inlet;field_simp [(count_pos n).ne']

theorem quantile_front (n:ℕ){t:ℝ}(ht:0<t):timeQ n (front n t)=t:=
  (front_decreasing n).injOn (quantile_pos n (front_pos n ht)) ht (front_quantile n (front_pos n ht))

theorem exp_front (n:ℕ){t:ℝ}(ht:0<t):exp (-front n t)=rapid t^(2*(n+1)):=by
  rw [←rpow_natCast,Real.rpow_def_of_pos (rapid_pos ht)];congr 1;unfold front count;push_cast;ring

theorem front_deriv (n:ℕ){t:ℝ}(ht:0<t):HasDerivAt (front n) (slope n t) t:=((rapid_deriv t).log (rapid_pos ht).ne').const_mul _

theorem front_jac (n:ℕ){t:ℝ}(ht:0<t):(-slope n t)*exp (-front n t)=(siteWeight n/2)*responseSite n t:=by
  rw [exp_front n ht,impulse_all_volumes];unfold slope profile drag
  let y:=rapid t;have hy:y≠0:=(rapid_pos ht).ne';change -(-(2*count n)*((1-y^2)/2/y))*y^(2*(n+1))=_
  change _=(siteWeight n/2)*(2*siteWeight n*(y^(2*n+1)-y^(2*n+3)))
  rw [show count n=siteWeight n^2 from (real_weight_square n).symm,show 2*(n+1)=2*n+2 by omega];simp only [pow_add];field_simp [hy]

theorem front_image (n:ℕ){R:ℝ}(hR:0<R):front n '' Ioi R=Ioo 0 (front n R):=by
  ext v;constructor
  · rintro ⟨t,ht,rfl⟩;exact ⟨front_pos n (hR.trans ht),front_decreasing n hR (hR.trans ht) ht⟩
  · rintro ⟨hv,hu⟩;refine ⟨timeQ n v,?_,front_quantile n hv⟩
    change R<timeQ n v;apply lt_of_not_ge;intro h
    have h' :=(front_decreasing n).antitoneOn (quantile_pos n hv) hR h
    change front n R≤front n (timeQ n v) at h';rw [front_quantile n hv] at h';linarith

theorem front_substitute (n:ℕ){R:ℝ}(hR:0<R)(f:ℝ→ℝ):
    (∫t in Ioi R,(siteWeight n/2*responseSite n t)*f t)=∫v in Ioo 0 (front n R),exp (-v)*f (timeQ n v):=by
  rw [←front_image n hR,integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi (fun t ht=>(front_deriv n (hR.trans ht)).hasDerivWithinAt) ((front_decreasing n).antitoneOn.mono (Ioi_subset_Ioi hR.le))]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;change _= (-slope n t)*(exp (-front n t)*f (timeQ n (front n t)))
  rw [quantile_front n (hR.trans ht),←mul_assoc,front_jac n (hR.trans ht)]

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.front_substitute
