import LQG.Phenomenology.QuantumDensityPoisson
import LQG.Phenomenology.SpectralWindowDominance

/-! # Physical spectral-window masses in the open density band
Finite continuous boundary limits of the *measured* diagonal resolvent
bound masses of arbitrarily narrow windows, locally uniformly in their
center. Hausdorff domination rules out any singular-continuous part on
the open physical band. -/
namespace LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology
noncomputable section

def densityLaw:Measure ℝ:=measure.map (fun s:SpectralPoints=>(s:ℝ))
instance lawFinite:IsFiniteMeasure densityLaw:=by unfold densityLaw;infer_instance

theorem ball_mass_le (x η:ℝ)(hη:0<η):
    densityLaw.real (closedBall x η)≤2*η*(-(siteResponse ((x:ℂ)+η*I)).im):=by
  let S:Set SpectralPoints:=(fun s:SpectralPoints=>(s:ℝ)) ⁻¹' closedBall x η
  have hS:MeasurableSet S:=measurable_subtypeVal measurableSet_closedBall
  have htag:densityLaw.real (closedBall x η)=measure.real S:=by
    unfold densityLaw Measure.real;rw [Measure.map_apply measurable_subtypeVal measurableSet_closedBall]
  let f:=kernel x η hη true
  have hf:Integrable (fun s=>f s) measure:=f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos (s:SpectralPoints):0≤f s:=div_nonneg hη.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hw:1/(2*η)*measure.real S≤∫s in S,f s ∂measure:=by
    apply setIntegral_ge_of_const_le_real hS (measure_ne_top _ _) _ hf.integrableOn
    intro s hs
    have hh:|x-(s:ℝ)|≤η:=by simpa only [Real.dist_eq,abs_sub_comm] using (show dist (s:ℝ) x≤η from hs)
    change 1/(2*η)≤η/((x-(s:ℝ))^2+η^2)
    have hsq:(x-(s:ℝ))^2≤η^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    apply (div_le_div_iff₀ (by positivity) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη))).mpr;nlinarith
  have hall:=hw.trans (setIntegral_le_integral hf (Eventually.of_forall hpos))
  have hP:=poisson_law x η hη
  change -(siteResponse ((x:ℂ)+η*I)).im=∫s,f s ∂measure at hP
  rw [←hP] at hall;rw [htag]
  exact (div_le_iff₀ (show 0<2*η by positivity)).mp (by convert hall using 1 <;> ring) |>.trans_eq (mul_comm _ _)

theorem local_windows {x:ℝ}(hx:0<x)(h1:x<1):
    ∃r:ℝ,0<r ∧ ∃c:ℝ,0<c ∧ ∀ y ∈ ball x r, ∀ (η:ℝ), (0<η) → (η<r) →
      densityLaw.real (closedBall y η)≤c*η:=by
  let m:=limitingResponse (coordinate (x:ℂ))
  obtain ⟨d,hd,hbound⟩:=Metric.tendsto_nhdsWithin_nhds.mp (upper_boundary_value hx h1) 1 (by norm_num)
  refine ⟨d/3,by positivity,2*(‖m‖+1),by positivity,?_⟩
  intro y hy η hη hη'
  let v:ℂ:=(y:ℂ)+η*I
  have hv:0<v.im:=by simpa [v] using hη
  have hdy:dist y x<d/3:=hy
  have hn:dist v (x:ℂ)<d:=by
    have ht:=dist_triangle v (y:ℂ) (x:ℂ)
    have he:dist v (y:ℂ)=η:=by simp [v,dist_eq_norm,abs_of_pos hη]
    have hr:dist (y:ℂ) (x:ℂ)=dist y x:=by simp [dist_eq_norm,←Complex.ofReal_sub]
    rw [he,hr] at ht;linarith
  have hr:dist (siteResponse v) m<1:=hbound hv hn
  have hn':‖siteResponse v‖≤‖m‖+1:=by have hh:=dist_triangle (siteResponse v) m 0;rw [dist_zero_right,dist_zero_right] at hh;linarith
  have hi:-(siteResponse v).im≤‖m‖+1:=le_trans (le_abs_self _ |>.trans_eq (abs_neg _)) ((Complex.abs_im_le_norm _).trans hn')
  calc
    _≤2*η*(-(siteResponse v).im):=ball_mass_le _ _ hη
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hi hη.le]

theorem open_band_ac:densityLaw.restrict (Ioo 0 1) ≪ (volume:Measure ℝ):=by
  choose r hr c hc hw using (fun x:Ioo (0:ℝ) 1=>local_windows x.property.1 x.property.2)
  let W:=fun x:Ioo (0:ℝ) 1=>ball (x:ℝ) (r x)
  have hW (x:Ioo (0:ℝ) 1):densityLaw.restrict (W x) ≪ volume:=
    ac_of_window measurableSet_ball (hr x) (hc x) (hw x)
  obtain ⟨T,hT,hcover⟩:=TopologicalSpace.isOpen_iUnion_countable W (fun _=>isOpen_ball)
  intro A hA
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hnull:∀x∈T,densityLaw (A∩W x)=0:=by
    intro x hx;rw [←Measure.restrict_apply' measurableSet_ball];exact hW x hA
  apply measure_mono_null (t:=⋃x∈T,A∩W x) _ ((measure_biUnion_null_iff hT).mpr hnull)
  intro p hp
  have hm:p∈⋃x,W x:=mem_iUnion.mpr ⟨⟨p,hp.2⟩,mem_ball_self (hr _)⟩
  rw [←hcover] at hm;obtain ⟨x,hx,hp'⟩:=mem_iUnion₂.mp hm
  exact mem_iUnion₂.mpr ⟨x,hx,hp.1,hp'⟩

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.open_band_ac
