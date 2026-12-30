import LQG.Continuum.HanAllFiniteCutoffs
import LQG.Continuum.HanClosedElectricSheets
/-! Han 2612.40411v1 Eq.(21): integrating only the unbounded boost fields
at fixed physical compact links is legitimate for *every* link configuration,
not just for almost all links from Fubini. The resulting complex weight is
continuous on the compact link space at any positive finite cutoff. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar BoostRadial LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def fixedCap (Y:BField V):ℝ≥0∞:=∏v:V,star kernel (frames (Y v))
theorem kernel_zero:kth 0=kernel:=by funext G;simp [kth]
theorem unconditioned_boost_bound (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ)(x:Both V):
 ‖model δ A l g x‖ₑ≤fixedCap x.1:=by
  unfold model fixedCap;rw [norm_prodE];simp_rw [norm_prodE]
  have P(v:V)(d:Plane):‖faceIntegral A l (-g) (faceList δ v d x)‖ₑ≤((faceList δ v d x).map kernel).prod:=by
    rw [←major_as_edges,←ofReal_norm];exact ENNReal.ofReal_le_ofReal (face_majorized _ ha _ _ hl _)
  calc _≤∏v:V,∏d:Plane,((faceList δ v d x).map kernel).prod:=by
         apply prod_le_prod;intro v _;apply prod_le_prod;intro d _;exact P v d
       _=_:=by
         have h(v:V)(d:Plane):((faceList δ v d x).map kernel).prod=
          ∏k:Fin 4,edgeValue kernel (pin (frames (x.1 (v+siteStep δ d k)))) (edgeTable (d,k)):=by simpa only [kernel_zero] using four_edges 0 δ v d x
         simp_rw [h];exact periodic_cover δ (fun v e=>edgeValue kernel (pin (frames (x.1 v))) e)
theorem fixedCap_meas:Measurable (fixedCap (V:=V)):=Finset.measurable_prod _ (fun v _=>star_meas.comp (frames_meas.comp (measurable_pi_apply v)))
theorem fixedCap_finite (Y:BField V):fixedCap Y≠⊤:=by
  unfold fixedCap CubeStar.star;apply ENNReal.prod_ne_top;intro v _
  apply ENNReal.prod_ne_top;intro e _;exact ENNReal.ofReal_ne_top
theorem fixedCap_cost:(∫⁻Y,fixedCap Y ∂siteBoosts V)<⊤:=by
  unfold fixedCap;rw [repeated_sites positiveLaw (fun p=>star kernel (frames p)) (star_meas.comp frames_meas)]
  have h: (∫⁻p,star kernel (frames p) ∂positiveLaw)=(∫⁻G,star kernel G ∂starHaar):=by simpa only [kernel_zero] using boost_star_law 0
  rw [h];exact ENNReal.pow_lt_top finite_seven_frames
theorem fixed_link_integrable (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ)(U:Links V):
 Integrable (fun Y:BField V=>model δ A l g (Y,U)) (siteBoosts V):=by
  refine ⟨((model_meas δ A l g).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,?_⟩
  exact (lintegral_mono (fun Y=>unconditioned_boost_bound δ ha hl g (Y,U))).trans_lt fixedCap_cost
theorem fixed_link_continuous (δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V):
 Continuous (fun U=>model δ A l g (Y,U)):=by
  simp_rw [←original_global,microModel,microFace,observe]
  apply continuous_finsetProd;intro v _;apply continuous_finsetProd;intro d _
  apply Continuous.div_const;apply continuous_finsetSum;intro N _;apply Continuous.const_mul
  apply continuous_finsetProd;intro i _;exact (read_cont δ v d _ g (fieldOf Y)).pow _
def effectiveWeight (δ:Axis→V)(A:ℕ)(l g:ℝ)(U:Links V):ℂ:=∫Y,model δ A l g (Y,U) ∂siteBoosts V
theorem effective_continuous (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 Continuous (effectiveWeight δ A l g):=by
  apply continuous_of_dominated (bound:=fun Y:BField V=>(fixedCap Y).toReal)
  · intro U;exact (fixed_link_integrable δ ha hl g U).aestronglyMeasurable
  · intro U;apply Filter.Eventually.of_forall;intro Y
    have e:=ENNReal.toReal_mono (fixedCap_finite Y) (unconditioned_boost_bound δ ha hl g (Y,U))
    simpa only [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using e
  · exact integrable_toReal_of_lintegral_ne_top fixedCap_meas.aemeasurable fixedCap_cost.ne
  · exact Filter.Eventually.of_forall (fixed_link_continuous δ A l g)
#print axioms fixed_link_integrable
#print axioms effective_continuous
end LQG.Continuum.HanPolar
