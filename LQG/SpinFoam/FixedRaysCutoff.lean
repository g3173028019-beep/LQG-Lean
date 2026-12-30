import LQG.SpinFoam.FixedRaysHaar
import LQG.SpinFoam.LorentzianCutoff

/-! Cartan balls are K-biinvariant. Thus even at finite cutoff every pair of
specified coherent rays has exactly the angularly averaged return divided
by d². This identifies the divergence coefficient of an individual link. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph MeasureTheory Complex Filter Set Edge Laplace LightlikePort
open scoped ENNReal Topology
noncomputable section

def cartanBall(T:ℝ):Set Frame:={G|coshDist G<Real.cosh T}
def rayWindow(γ:ℝ)(n:ℕ)(ξ η:Spinor)(T:ℝ):ℝ≥0∞:=
      ∫⁻G in cartanBall T,ENNReal.ofReal (‖physicalFace γ n 1 G ξ η‖^2) ∂haarC

theorem translate_window (T:ℝ)(F:Frame→ℝ≥0∞)(g:rotations):
  (∫⁻G in cartanBall T,F (shiftedFrame g G) ∂haarC)=∫⁻G in cartanBall T,F G ∂haarC:=by
  have m:MeasurableSet (cartanBall T):=measurableSet_lt continuous_coshDist.measurable measurable_const
  have inv(G:Frame):coshDist (shiftedFrame g G)=coshDist G:=by
    simpa [shiftedFrame] using recenter_radial 1 G g.1 g.2
  have H(G:Frame):(cartanBall T).indicator (fun Y=>F (shiftedFrame g Y)) G=(cartanBall T).indicator F (shiftedFrame g G):=by
    by_cases p:coshDist G<Real.cosh T <;> simp [cartanBall,Set.indicator,inv,p]
  rw [←lintegral_indicator m,←lintegral_indicator m];simp only [H]
  exact reference_power_translate _ _

theorem exact_ray_window (γ:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(T:ℝ):
  windowedReturn γ n T=ENNReal.ofReal (((n:ℝ)+1)^2)*rayWindow γ n ξ η T:=by
  let d:ℝ≥0∞:=ENNReal.ofReal (((n:ℝ)+1)^2)
  let F(G:Frame):=ENNReal.ofReal (‖referenceFace γ n G‖^2)
  let J(G:Frame)(g:rotations):=d*F (shiftedFrame g G)
  have shiftC:Continuous (fun p:Frame×rotations=>shiftedFrame p.2 p.1):=
    ((compact_embed_cont.comp (continuous_fst.comp continuous_snd)).inv).mul
       (continuous_fst.mul (compact_embed_cont.comp (continuous_snd.comp continuous_snd)))
  have jm:Measurable (Function.uncurry J):=measurable_const.mul ((ENNReal.measurable_ofReal.comp ((reference_meas γ n).norm.pow_const 2)).comp shiftC.measurable)
  have fi(G:Frame):Integrable (polarizationPower γ n 1 G) rotationMeasure:=by
    have M:Measurable (polarizationPower γ n 1 G):=by
      change Measurable (fun g:rotations=>‖physicalFace γ n 1 G (ray g.1) (reverseRay (ray g.2))‖^2)
      simp_rw [shift_face];exact ((reference_meas γ n).norm.pow_const 2).comp
        (shiftC.comp (continuous_const.prodMk continuous_id)).measurable
    apply (integrable_const (μ:=rotationMeasure) (1:ℝ)).mono' M.aestronglyMeasurable
    apply Eventually.of_forall;intro g
    rw [polarizationPower,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (physical_norm_at_most_one γ n 1 G (ray_unit _) (reverse_is_unit (ray_unit _)))
  have e(G:Frame):ENNReal.ofReal (dressedReturn γ n G)=∫⁻g,J G g ∂rotationMeasure:=by
    rw [dressedReturn,ENNReal.ofReal_mul (sq_nonneg _),ofReal_integral_eq_lintegral_ofReal (fi G)
      (Eventually.of_forall fun g=>sq_nonneg _)]
    simp only [J,F,polarizationPower,shift_face]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let v:rotations:=(lift ξ hx,lift (antipode η) ((sizeSq_antipode _).trans hy))
  have eta:reverseRay (antipode η)=η:=by simp [reverseRay,antipode]
  have ref(G:Frame):physicalFace γ n 1 G ξ η=referenceFace γ n (shiftedFrame v G):=by
    simpa only [v,ray_lift,eta] using shift_face γ n G v
  change (∫⁻G in cartanBall T,ENNReal.ofReal (dressedReturn γ n G) ∂haarC)=_
  simp_rw [e];rw [lintegral_lintegral_swap jm.aemeasurable]
  have inner(g:rotations):(∫⁻G in cartanBall T,J G g ∂haarC)=d*(∫⁻G in cartanBall T,F G ∂haarC):=by
    change (∫⁻G in cartanBall T,d*F (shiftedFrame g G) ∂haarC)=_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,translate_window]
  simp only [inner,lintegral_const,measure_univ,mul_one]
  unfold rayWindow;simp_rw [ref]
  rw [translate_window T F v]

theorem ray_window_slope (γ:ℝ){n:ℕ}(hn:0<n){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
   Tendsto (fun T:ℝ=>(rayWindow γ n ξ η T).toReal/T) atTop (𝓝 (8*Real.pi^3/((n:ℝ)^2*(1+γ^2)))):=by
  have H:=(window_slope γ hn).div_const (((n:ℝ)+1)^2)
  have p:0<((n:ℝ)+1)^2:=by positivity
  convert H using 1
  · funext T;rw [exact_ray_window γ n hx hy T,ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le];field_simp
  · field_simp;ring

#print axioms exact_ray_window
#print axioms ray_window_slope
end
end LQG.SpinFoam.Magnetic
