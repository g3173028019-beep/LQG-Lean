import LQG.Continuum.HanPolarPlaquette
/-! Eq.(3) itself with normalized Haar on independent compact *links* and
isotropic hyperboloid measures at seven independent incidence boosts per
site. Unlike the auxiliary half-frame word this result integrates the true
interleaved Wilson links of Eq.(1) shared by neighboring plaquettes. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped ENNReal Topology
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar BoostRadial HanFace CenterResidue LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
abbrev siteBoosts (V:Type*)[Fintype V]:Measure (BField V):=Measure.pi fun _:V=>positiveLaw
abbrev linkRotations (V:Type*)[Fintype V]:Measure (Links V):=graphHaar (V×Axis)
abbrev originalMeasure (V:Type*)[Fintype V]:Measure (Both V):=(siteBoosts V).prod (linkRotations V)
instance linkProb (V:Type*)[Fintype V]:IsProbabilityMeasure (linkRotations V):=by unfold linkRotations graphHaar;infer_instance
theorem original_bound {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1  ≤  m):
 (∫⁻x,‖model δ (3*m+1) (t^3/4) g x‖ₑ ∂originalMeasure V) ≤ 
 (prefactor^6*(3*(rateBudget m)^7))^(Fintype.card V):=by
  let J(y:BConfig):=prefactor^6*star (kth m) (frames y)
  have S:Measurable (star (kth m):Config→ℝ≥0∞):=by
    apply Finset.measurable_prod;intro e _;exact (kth_meas m).comp (G_meas e)
  have j:Measurable J:=measurable_const.mul (S.comp frames_meas)
  have P:Measurable (fun x:BField V=>∏v:V,J (x v)):=Finset.measurable_prod _ (fun v _=>j.comp (measurable_pi_apply v))
  have K:(∫⁻x:Both V,∏v:V,J (x.1 v) ∂originalMeasure V)=(∫⁻y,J y ∂positiveLaw)^(Fintype.card V):=by
    rw [lintegral_prod (μ:=siteBoosts V) (ν:=linkRotations V) (fun x:Both V=>∏v:V,J (x.1 v)) (P.comp measurable_fst).aemeasurable]
    simp only [lintegral_const,measure_univ,mul_one]
    exact repeated_sites positiveLaw J j
  apply (lintegral_mono (fun x=>polar_density ht δ g x hm)).trans;rw [K]
  have C:(∫⁻y,J y ∂positiveLaw)=prefactor^6*(∫⁻G,star (kth m) G ∂starHaar):=by
    unfold J;rw [lintegral_const_mul (f:=fun y=>star (kth m) (frames y)) _ (S.comp frames_meas),boost_star_law]
  rw [C];apply pow_le_pow_left;apply mul_le_mul' le_rfl
  have h:=joint_majorant LQG.SpinFoam.LightlikePort.haarC (kth m) (kth_meas m) (kth_one m) (kth_inv m)
  calc _  ≤  3*(oneRadialCost m)^7:=h.trans_eq (by unfold oneRadialCost;ring)
       _  ≤  _:=by gcongr;exact one_radial_rate hm
theorem rateBudget_finite (m:ℕ):rateBudget m≠⊤:=by
  unfold rateBudget;apply ENNReal.add_ne_top.mpr;constructor
  · apply ENNReal.mul_ne_top cubic_majorant.ne;exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
theorem source_integrable {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1  ≤  m):
 Integrable (model δ (3*m+1) (t^3/4) g) (originalMeasure V):=by
  refine ⟨(model_meas δ _ _ g).aestronglyMeasurable,(original_bound ht δ g hm).trans_lt ?_⟩
  apply ENNReal.pow_lt_top;apply ENNReal.mul_lt_top
  · exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr (rateBudget_finite m)))
theorem source_4torus {t:ℝ}(ht:t∈band)(N:ℕ)[NeZero N](g:ℝ){m:ℕ}(hm:1  ≤  m):
 (∫⁻x,‖model (step N) (3*m+1) (t^3/4) g x‖ₑ ∂originalMeasure (Torus N))  ≤ 
 (prefactor^6*(3*(rateBudget m)^7))^(N^4):=by
  simpa only [Torus,Fintype.card_fun,Fintype.card_fin,ZMod.card] using original_bound ht (step N) g hm
#print axioms original_bound
#print axioms source_integrable
#print axioms source_4torus
end LQG.Continuum.HanPolar
