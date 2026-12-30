import LQG.SpinFoam.RapidityCutoffLaw

/-! A true geodesic Cartan ball in the group, not a one-dimensional toy
cutoff. For spin j>0 its two-pass *dimension-weighted* average grows with
slope 4π³ · 2(n+1)²/[n²(1+γ²)] in the specified Haar normalization. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Finset Filter Real LightlikePort
open scoped ENNReal Topology
noncomputable section

def windowedReturn(γ:ℝ)(n:ℕ)(T:ℝ):ℝ≥0∞:=
  ∫⁻G in {G:Frame|coshDist G < cosh T},ENNReal.ofReal (dressedReturn γ n G) ∂haarC

theorem window_exact (γ:ℝ)(n:ℕ){T:ℝ}(hT:0 ≤ T):
    windowedReturn γ n T=ENNReal.ofReal (4*Real.pi^3)*ENNReal.ofReal (∫R in (0:ℝ)..T,radialReturn γ n R):=by
  let A:= {G:Frame|coshDist G < cosh T}
  have measA:MeasurableSet A:=measurableSet_lt continuous_coshDist.measurable measurable_const
  let F(t:ℝ):=(Iio (cosh T)).indicator (fun x=>ENNReal.ofReal (magneticMass γ (arcosh x) n)) t
  have am:Measurable arcosh:=by unfold arcosh;fun_prop
  have mm:Measurable (fun R:ℝ=>magneticMass γ R n):=Finset.measurable_fun_sum _ (fun k _=>(transfer_rapidity_meas γ n k).norm.pow_const 2)
  have mf:Measurable F:=(ENNReal.measurable_ofReal.comp (mm.comp am)).indicator measurableSet_Iio
  have ev(G:Frame):A.indicator (fun g=>ENNReal.ofReal (dressedReturn γ n g)) G=F (coshDist G):=by
    by_cases h:coshDist G < cosh T <;> simp [F,A,h,intrinsic_response]
  change (∫⁻G in A,ENNReal.ofReal (dressedReturn γ n G) ∂haarC)=_
  rw [←lintegral_indicator measA];simp_rw [ev];rw [lintegral_coshDist_sinh mf]
  congr 1
  have cen(R:ℝ)(hR:R∈Ioi (0:ℝ)):
    ENNReal.ofReal (sinh R^2)*F (cosh R)=(Iio T).indicator (fun x=>ENNReal.ofReal (radialReturn γ n x)) R:=by
    have pos:0<R:=hR
    have iff:cosh R < cosh T ↔ R<T:=by rw [cosh_lt_cosh,abs_of_pos pos,abs_of_nonneg hT]
    by_cases h:R<T <;> simp [F,iff,Set.mem_Iio,h,arcosh_cosh pos.le,radialReturn,magneticMass,ENNReal.ofReal_mul (sq_nonneg (sinh R))]
  rw [setLIntegral_congr_fun measurableSet_Ioi cen,lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi,Measure.restrict_congr_set Ioo_ae_eq_Ioc,intervalIntegral.integral_of_le hT]
  have hi:IntegrableOn (radialReturn γ n) (Ioc 0 T):=by
    apply (integrableOn_const (C:=((n:ℝ)+1)*sinh T^2) (s:=Ioc (0:ℝ) T)).mono' (return_meas γ n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with R h
    rw [Real.norm_of_nonneg (by unfold radialReturn;positivity)]
    exact (radius_bound γ n R).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sinh_nonneg_iff.mpr h.1.le) (sinh_le_sinh.mpr h.2) 2) (by positivity))
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun R=>by unfold radialReturn;positivity)).symm

theorem window_slope (γ:ℝ){n:ℕ}(hn:0<n):
   Tendsto (fun T:ℝ=>(windowedReturn γ n T).toReal/T) atTop
     (𝓝 ((4*Real.pi^3)*(2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2))))):=by
  apply ((linear_cutoff γ hn).const_mul (4*Real.pi^3)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have pos:0 ≤ ∫R in (0:ℝ)..T,radialReturn γ n R:=intervalIntegral.integral_nonneg hT (fun R _=>by unfold radialReturn;positivity)
  rw [window_exact γ n hT,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal pos]
  ring
#print axioms window_exact
#print axioms window_slope
end
end LQG.SpinFoam.Magnetic
