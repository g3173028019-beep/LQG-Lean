import LQG.Kinematics.KSRankTwoPhysicalCharts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
/-! Ordinary pinned bridge: real rank-three phase-density truncation
on an invariant finite volume. The coframe primitive itself need not
be integrable at the boundary of the rank-three stratum. -/
noncomputable section
namespace LQG.Kinematics.KS.RankInterface.Real
open MeasureTheory Filter Topology
def clip (n:ℕ)(x:ℝ):ℝ:=max (-(n:ℝ)) (min (n:ℝ) x)
theorem clip_bound (n:ℕ)(x:ℝ):|clip n x|≤n:=by
 rw [abs_le];constructor
 · apply le_max_left
 · apply max_le
   · linarith [Nat.cast_nonneg (α:=ℝ) n]
   · apply min_le_left
theorem clip_contr (n:ℕ)(x y:ℝ):|clip n x-clip n y|≤|x-y|:=by
 unfold clip
 calc
  _ ≤ |min (n:ℝ) x-min (n:ℝ) y| :=by
    simpa only [max_comm (-(n:ℝ))] using
      (abs_max_sub_max_le_abs (min (n:ℝ) x) (min (n:ℝ) y) (-(n:ℝ)))
  _ ≤ |x-y|:=by
    simpa [sub_self,abs_nonneg] using abs_min_sub_min_le_max (n:ℝ) x (n:ℝ) y
theorem clip_tends (x:ℝ):Tendsto (fun n:ℕ=>clip n x) atTop (𝓝 x):=by
 apply tendsto_const_nhds.congr'
 obtain ⟨N,hN⟩:=exists_nat_ge |x|
 filter_upwards [eventually_ge_atTop N] with n hn
 have lim:|x|≤(n:ℝ):=hN.trans (by exact_mod_cast hn)
 have h1:=abs_le.mp lim
 simp [clip,min_eq_right h1.2,max_eq_right h1.1]
theorem integral_difference {X:Type*}[MeasurableSpace X]{μ:Measure X}[IsFiniteMeasure μ]
 (φ:X≃ᵐX)(inv:MeasurePreserving φ μ μ)(F:X→ℝ)(hm:Measurable F)
 (hd:Integrable (fun x=>F x-F (φ x)) μ):
 (∫x,F x-F (φ x) ∂μ)=0:=by
 let v:=fun n:ℕ=>fun x:X=>clip n (F x)
 have meas:∀n,Measurable (v n):=by
  intro n;dsimp [v,clip];fun_prop
 have iv:∀n,Integrable (v n) μ:=by
  intro n;apply (integrable_const (n:ℝ)).mono' (meas n).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by simpa [v,Real.norm_eq_abs] using clip_bound n (F x))
 have iw:∀n,Integrable (fun x=>v n (φ x)) μ:=by
  intro n;exact (iv n).comp_measurePreserving inv
 have iz:∀n,(∫x,v n x-v n (φ x) ∂μ)=0:=by
  intro n;rw [integral_sub (iv n) (iw n),inv.integral_comp',sub_self]
 have lim:Tendsto (fun n=>∫x,v n x-v n (φ x) ∂μ) atTop (𝓝 (∫x,F x-F (φ x) ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun x=>‖F x-F (φ x)‖)
  · intro n;exact ((iv n).sub (iw n)).aestronglyMeasurable
  · exact hd.norm
  · intro n;exact ae_of_all _ (fun x=>by simpa [v,Real.norm_eq_abs] using clip_contr n (F x) (F (φ x)))
  · exact ae_of_all _ (fun x=>(clip_tends (F x)).sub (clip_tends (F (φ x))))
 simp only [iz] at lim
 exact tendsto_nhds_unique lim tendsto_const_nhds
#print axioms integral_difference
end LQG.Kinematics.KS.RankInterface.Real
