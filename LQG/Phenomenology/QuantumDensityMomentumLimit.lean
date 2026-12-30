import LQG.Phenomenology.QuantumDensityMomentumCore

/-! # Independent scalar momentum check of the sharply prepared density
The measured density and the scalar-momentum quadratic form divided by
the squared reference volume are not equal at finite width. The actual
dressing and the operator residual control their difference and make
the same classical relation emerge along the constructed quantum family. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.FlatFLRW
open Real Complex Filter
open scoped Topology InnerProductSpace
noncomputable section

def densityMean (u:Hilb):ℝ:=(inner ℂ u (dimensionlessDensity u)).re

theorem mean_as_square (u:Hilb):densityMean u=‖diffusionOp u‖^2:=(diffusionOp.apply_norm_sq_eq_inner_adjoint_right u).symm

theorem mean_difference (u v:Hilb):|densityMean v-densityMean u|≤‖v-u‖*(‖v‖+‖u‖):=by
  rw [mean_as_square,mean_as_square,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have ha:|‖diffusionOp v‖-‖diffusionOp u‖|≤‖v-u‖:=by
    exact (abs_norm_sub_norm_le ..).trans (by rw [←map_sub];exact diffusion_contracts _)
  rw [mul_comm (‖diffusionOp v‖+‖diffusionOp u‖)]
  exact mul_le_mul ha (add_le_add (diffusion_contracts v) (diffusion_contracts u)) (by positivity) (by positivity)

theorem mean_from_residual (u:Hilb)(hu:‖u‖=1)(x:ℝ):
    |densityMean u-x|≤‖dimensionlessDensity u-(x:ℂ) • u‖:=by
  have he:inner ℂ u u=1:=by rw [inner_self_eq_norm_sq_to_K,hu];simp
  have hp:(inner ℂ u (dimensionlessDensity u-(x:ℂ) • u)).re=densityMean u-x:=by
    rw [inner_sub_right,inner_smul_right,he,mul_one,Complex.sub_re,Complex.ofReal_re];rfl
  rw [←hp];exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans (by rw [hu,one_mul]))

theorem width_momentum_error (M:Model){hb:ℝ}(hh:0<hb)(L:ℕ){z:ℂ}(hz:‖z‖=1){x:ℝ}(he:band z=(x:ℂ)):
    |scalarP2 M hb L z/(2*rhoC M*referenceV M hb L^2)-x|≤relWidth L*(2+relWidth L)+6*windowScale L:=by
  let u:=primary L z;let v:=raisedVolume L z
  have hu:‖u‖=1:=box_unit hz _ _
  have hv:‖v-u‖≤relWidth L:=raised_difference _ hz
  have hn:‖v‖≤1+relWidth L:=by calc
    _=‖(v-u)+u‖:=by rw [sub_add_cancel]
    _≤‖v-u‖+‖u‖:=norm_add_le .. 
    _≤_:=by rw [hu];linarith
  have hD:=box_residual hz (N:=L^2+1) (by omega) L;rw [he] at hD
  rw [packet_momentum_in_units M hh];change |densityMean v-x|≤_
  calc _≤|densityMean v-densityMean u|+|densityMean u-x|:=abs_sub_le .. 
       _≤‖v-u‖*(‖v‖+‖u‖)+6*windowScale L:=add_le_add (mean_difference u v) ((mean_from_residual u hu x).trans hD)
       _≤_:=add_le_add (mul_le_mul hv (show ‖v‖+‖u‖≤2+relWidth L by rw [hu];linarith) (by positivity) (width_nonneg L)) le_rfl

theorem in_model_momentum_limit (M:Model){hb:ℝ}(hh:0<hb){z:ℂ}(hz:‖z‖=1){x:ℝ}(he:band z=(x:ℂ)):
    Tendsto (fun L:ℕ=>scalarP2 M hb L z/(2*rhoC M*referenceV M hb L^2)) atTop (𝓝 x):=by
  have hs:Tendsto windowScale atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hw:Tendsto relWidth atTop (𝓝 0):=relative_window_vanishes
  have bound:= (hw.mul (tendsto_const_nhds (x:=(2:ℝ)) |>.add hw)).add (hs.const_mul 6)
  simp only [zero_mul,mul_zero,add_zero] at bound
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) (fun L=>width_momentum_error M hh L hz he) bound

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.in_model_momentum_limit
