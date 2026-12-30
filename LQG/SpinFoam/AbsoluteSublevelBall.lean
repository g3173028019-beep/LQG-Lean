import LQG.SpinFoam.ReggeChartLebesgue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A real local minimum of the attenuation in the authentic 44-real-
dimensional frame/ray chart forces a *lower* small-sublevel measure.
A C² numerator estimate and positive Haar density suffice. In particular
it is unnecessary to suppose real-part Hessian invertibility. -/
namespace LQG.SpinFoam.GroupHessian.AbsoluteSublevel
open Metric Set Filter MeasureTheory Module
open scoped Topology ContDiff ENNReal
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
theorem upper_quadratic(f:E→ℝ)(sm:ContDiffAt ℝ 2 f 0)(f0:f 0=0)(mn:IsLocalMin f 0):
    ∃C:ℝ, 0<C ∧ ∀ᶠ x in 𝓝 (0:E),f x≤C*‖x‖^2:=by
  obtain ⟨L,S,sn,lip⟩:=(sm.fderiv_right (m:=1) (by norm_num)).exists_lipschitzOnWith
  have dg:∀ᶠ x in 𝓝 (0:E),DifferentiableAt ℝ f x:=(sm.eventually (by norm_num)).mono (fun x hx=>hx.differentiableAt (by norm_num))
  obtain ⟨r,rp,bd⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem sn dg)
  refine ⟨(L:ℝ)+1,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:E) rp] with x hx
  have d:‖x‖<r:=by simpa [Metric.mem_ball] using hx
  let W:=closedBall (0:E) ‖x‖
  have incl:W⊆ball 0 r:=closedBall_subset_ball d
  have tz:0∈S:=(bd (Metric.mem_ball_self rp)).1
  have K(y:E)(hy:y∈W):‖fderiv ℝ f y‖≤(L:ℝ)*‖x‖:=by
    have le:=lip.dist_le_mul y (bd (incl hy)).1 0 tz
    rw [mn.fderiv_eq_zero,dist_zero_right,dist_zero_right] at le
    exact le.trans (mul_le_mul_of_nonneg_left (by simpa [W,mem_closedBall] using hy) L.coe_nonneg)
  have H:‖f x-f 0‖≤((L:ℝ)*‖x‖)*‖x-0‖:=
    (convex_closedBall (0:E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy=>(bd (incl hy)).2) K (mem_closedBall_self (norm_nonneg x)) (by simp [W,mem_closedBall])
  rw [f0,sub_zero,sub_zero,Real.norm_eq_abs] at H
  nlinarith [le_abs_self (f x),sq_nonneg ‖x‖]
variable [MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]{μ:Measure E}[μ.IsAddHaarMeasure]
theorem weighted_ball(f ρ:E→ℝ)(sm:ContDiffAt ℝ 2 f 0)(f0:f 0=0)(mn:IsLocalMin f 0)
    (cont:ContinuousAt ρ 0)(pos:0<ρ 0)(dim:finrank ℝ E=44){U:Set E}(hu:U∈𝓝 0):
    ∃c:ℝ,0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (c*t^44)≤∫⁻x in {q | q∈U ∧ f q≤t^2},ENNReal.ofReal (ρ x) ∂μ:=by
  obtain ⟨C,cp,H⟩:=upper_quadratic f sm f0 mn
  let d:ℝ:=(C+1)⁻¹
  have dp:0<d:=inv_pos.mpr (by positivity)
  have small:C*d^2≤1:=by dsimp [d];field_simp; nlinarith [sq_nonneg C]
  have nn:∀ᶠ x in 𝓝 (0:E),ρ 0/2<ρ x:=cont.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r,rp,B⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem hu (Filter.inter_mem H nn))
  let v:=μ.real (ball (0:E) 1)
  have vt:μ (ball (0:E) 1)≠⊤:=measure_ball_lt_top.ne
  have vp:0<v:=ENNReal.toReal_pos (measure_ball_pos μ (0:E) (by norm_num:0<(1:ℝ))).ne' vt
  refine ⟨(ρ 0/2)*d^44*v,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show 0<r/d from div_pos rp dp))] with t tp td
  change 0<t at tp
  have rd:0<d*t:=mul_pos dp tp
  have lim:d*t<r:=by rw [mul_comm];exact (lt_div_iff₀ dp).mp td
  have ins:ball (0:E) (d*t)⊆{q | q∈U ∧ f q≤t^2}:=by
    intro q hq;have hs:=B (ball_subset_ball lim.le hq)
    refine ⟨hs.1,hs.2.1.trans ?_⟩
    have sz:‖q‖≤d*t:=by exact le_of_lt (by simpa [Metric.mem_ball] using hq)
    calc C*‖q‖^2≤C*(d*t)^2:=by gcongr
         _≤t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr small) (sq_nonneg t), sq_nonneg (d*t)]
  calc ENNReal.ofReal ((ρ 0/2)*d^44*v*t^44) = ENNReal.ofReal (ρ 0/2)*μ (ball (0:E) (d*t)):=by
          rw [μ.addHaar_ball_of_pos _ rd,dim,←ENNReal.ofReal_toReal vt];change _= _*(_*ENNReal.ofReal v)
          rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)];congr 1;ring
       _ = ∫⁻_ in ball (0:E) (d*t),ENNReal.ofReal (ρ 0/2) ∂μ:=by simp
       _ ≤ ∫⁻q in ball (0:E) (d*t),ENNReal.ofReal (ρ q) ∂μ:=by
         apply setLIntegral_mono' Metric.isOpen_ball.measurableSet;intro q hq
         exact ENNReal.ofReal_le_ofReal (B (ball_subset_ball lim.le hq)).2.2.le
       _ ≤ _:=lintegral_mono_set ins
#print axioms weighted_ball
end
end LQG.SpinFoam.GroupHessian.AbsoluteSublevel
