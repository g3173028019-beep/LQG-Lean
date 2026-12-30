import LQG.Kinematics.KSSemianalyticMatterCut
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
/-! Pinned Mathlib: explicit compactly supported semialgebraic C^k
gauge angles that vanish at every charged vertex, have positive bulk
divergence pairing, and separately interpolate each marked vertex. -/
noncomputable section
namespace LQG.Kinematics.KS.OneRank.RealTests
open Set MeasureTheory Metric Filter
open scoped BigOperators Topology
abbrev Point:=EuclideanSpace ℝ (Fin 3)
def pp (k:ℕ)(t:ℝ):ℝ:=(max t 0)^(2*k+1)
private theorem oddpower (k:ℕ)(t:ℝ):
 pp k t=((t^2:ℝ)^((k:ℝ)+1/2)+t^(2*k+1))/2:=by
 have absid:(t^2:ℝ)^((k:ℝ)+1/2)=|t|^(2*k+1):=by
  rw [←sq_abs t,←Real.rpow_natCast |t| 2,←Real.rpow_mul (abs_nonneg t)]
  rw [←Real.rpow_natCast |t| (2*k+1)];congr 1;push_cast;ring
 rw [absid];by_cases h:0≤t
 · simp [pp,h,max_eq_left,abs_of_nonneg,add_self_div_two]
 · have a:=le_of_not_ge h
   have e:(-t)^(2*k+1)= -(t^(2*k+1)):=by rw [pow_add,pow_mul,pow_add,pow_mul];ring
   simp [pp,abs_of_nonpos a,max_eq_right a,e]
theorem pp_regular (k:ℕ):ContDiff ℝ k (pp k):=by
 have h:ContDiff ℝ k (fun t:ℝ=>(t^2:ℝ)^((k:ℝ)+1/2)):=
  (Real.contDiff_rpow_const_of_le (n:=k) (p:=(k:ℝ)+1/2) (by linarith)).comp (contDiff_id.pow 2)
 have n:(pp k)=(fun t:ℝ=>((t^2:ℝ)^((k:ℝ)+1/2)+t^(2*k+1))/2):=funext (oddpower k)
 rw [n];exact (h.add (contDiff_id.pow _)).div_const _
def test (k:ℕ)(S:Finset Point)(p:Point)(r:ℝ)(x:Point):ℝ:=
 (∏v∈S,‖x-v‖^2)*pp k (r^2-‖x-p‖^2)
theorem regular (k:ℕ)(S:Finset Point)(p:Point)(r:ℝ):ContDiff ℝ k (test k S p r):=by
 unfold test;apply ContDiff.mul
 · exact ContDiff.prod (fun v _=> (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
 · exact (pp_regular k).comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
theorem at_mark {k:ℕ}{S:Finset Point}{p v:Point}{r:ℝ}(h:v∈S):test k S p r v=0:=by
 unfold test;rw [Finset.prod_eq_zero h (by simp),zero_mul]
theorem positive_inside {k:ℕ}{S:Finset Point}{p v:Point}{r:ℝ}(h:v∈ball p r)(n:v∉S):
 0<test k S p r v:=by
 have hr:=Metric.mem_ball.mp h;rw [dist_eq_norm] at hr;have nn:=norm_nonneg (v-p)
 unfold test pp
 refine mul_pos (Finset.prod_pos fun z hz=>sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun q=>n (q ▸ hz))))) ?_
 exact pow_pos (lt_of_lt_of_le (by nlinarith : 0<r^2-‖v-p‖^2) (le_max_left _ _)) _
theorem nonneg_test (k:ℕ)(S:Finset Point)(p:Point)(r:ℝ)(v:Point):0≤test k S p r v:=by
 unfold test pp;exact mul_nonneg (Finset.prod_nonneg fun z _=>sq_nonneg _) (pow_nonneg (le_max_right _ _) _)
theorem outside {k:ℕ}{S:Finset Point}{p v:Point}{r:ℝ}(r0:0≤r)(h:v∉ball p r):test k S p r v=0:=by
 have a:r≤‖v-p‖:=by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using h
 have b:r^2-‖v-p‖^2≤0:=by nlinarith [norm_nonneg (v-p)]
 simp [test,pp,max_eq_right b]
/-- A continuous nonzero density cannot be canceled by any fixed
finite set of point charges in the tested connected stabilizer. -/
theorem diffuse (k:ℕ)(S:Finset Point)(D:Point→ℝ)(c:Continuous D){p:Point}(pos:0<D p):
 ∃r>0,(∀v∈S,test k S p r v=0) ∧ 0<∫x,test k S p r x*D x:=by
 obtain ⟨r,rr,good⟩:=Metric.mem_nhds_iff.mp ((c.isOpen_preimage _ isOpen_Ioi).mem_nhds pos)
 have co:Continuous (fun x=>test k S p r x*D x):=(regular k S p r).continuous.mul c
 have support:HasCompactSupport (fun x=>test k S p r x*D x):=by
  apply HasCompactSupport.intro' (isCompact_closedBall p r) isClosed_closedBall
  intro x hx;rw [outside rr.le (fun h=>hx (ball_subset_closedBall h)),zero_mul]
 have val:0≤(fun x=>test k S p r x*D x):=by
  intro x;by_cases q:x∈ball p r
  · exact mul_nonneg (nonneg_test ..) (le_of_lt (good q))
  · rw [outside rr.le q,zero_mul]
 have inf:Set.Infinite (ball p r):=infinite_of_mem_nhds p (ball_mem_nhds p rr)
 obtain ⟨v,iv,n⟩:=inf.exists_notMem_finset S
 refine ⟨r,rr,fun v hv=>at_mark hv,integral_pos_of_integrable_nonneg_ne_zero co (co.integrable_of_hasCompactSupport support) val ?_⟩
 exact ne_of_gt (mul_pos (positive_inside iv n) (good iv))
#print axioms regular
#print axioms diffuse
end LQG.Kinematics.KS.OneRank.RealTests
