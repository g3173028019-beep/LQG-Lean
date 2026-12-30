import LQG.Continuum.HanActualBoostLocalization
/-! Disintegration with an inserted observable. The plaquette cutoff alone
does not determine the distribution of its coordinate events; transport a
test together with the density, rather than silently reusing a vacuum law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar BoostRadial LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
def toPolar (δ:Axis→V)(Z:DrawField V):Both V:=((unpack Z).1,effective δ (unpack Z).2)
theorem observable_law (δ:Axis→V){F:CubeStar.Field V→ℝ≥0∞}{P:Both V→ℝ≥0∞}
 (hf:Measurable F)(hp:Measurable P)(point:∀Z,F (toFrames Z)=P (toPolar δ Z)):
 (∫⁻X,F X ∂siteMeasure V)=∫⁻Y,P Y ∂originalMeasure V:=by
  let J(p:BField V×RField V):=P (p.1,effective δ p.2)
  have hj:Measurable J:=hp.comp (measurable_fst.prodMk ((effective_meas δ).comp measurable_snd))
  calc _=∫⁻Z,F (toFrames Z) ∂draws V:=(frames_law.lintegral_comp hf).symm
       _=∫⁻Z,J (unpack Z) ∂draws V:=lintegral_congr point
       _=∫⁻Y,J Y ∂(siteBoosts V).prod (rotations V):=split_law.lintegral_comp hj
       _=∫⁻Y,∫⁻W,J (Y,W) ∂rotations V ∂siteBoosts V:=lintegral_prod J hj.aemeasurable
       _=∫⁻Y,∫⁻U,P (Y,U) ∂linkRotations V ∂siteBoosts V:=by
         apply lintegral_congr;intro Y;exact effective_law δ (hp.comp (measurable_const.prodMk measurable_id))
       _=_:=(lintegral_prod (μ:=siteBoosts V) (ν:=linkRotations V) _ hp.aemeasurable).symm
theorem geometric_transport (δ:Axis→V)(A:ℕ)(l g:ℝ){E:Set (CubeStar.Field V)}{T:Set (Both V)}
 (he:MeasurableSet E)(ht:MeasurableSet T)(point:∀Z,toFrames Z∈E ↔ toPolar δ Z∈T):
 (∫⁻X in E,‖fullModel δ A l g X‖ₑ ∂siteMeasure V)=∫⁻p in T,‖model δ A l g p‖ₑ ∂originalMeasure V:=by
  rw [←lintegral_indicator he,←lintegral_indicator ht]
  apply observable_law δ ((full_measurable δ A l g).enorm.indicator he) ((model_meas δ A l g).enorm.indicator ht)
  intro Z
  by_cases h:toFrames Z∈E
  · rw [indicator_of_mem h,indicator_of_mem ((point Z).mp h),point_compare];rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (fun a=>h ((point Z).mpr a))]
def polarAway (δ:Axis→V)(p:V×Plane)(k:Fin 4)(d:ℝ):Set (Both V):=
 {Y|d ≤ rDist (rel δ p.1 p.2 k (fieldOf Y.1))}
theorem frame_invariant (δ:Axis→V)(p:V×Plane)(k:Fin 4)(Z:DrawField V):
 rDist (unrotated δ p.1 p.2 k (toFrames Z))=rDist (rel δ p.1 p.2 k (fieldOf (toPolar δ Z).1)):=by
  change rDist ((rel δ p.1 p.2 k (pinned (toFrames Z)))⁻¹)=_
  rw [full_retag,rel_retag];unfold rDist;rw [inv_coshDist];exact congrArg Real.arcosh (coshDist_SU2_mul_mul (rIn δ (pad (unpack Z).2) p.1 p.2 k)⁻¹ (rOut δ (pad (unpack Z).2) p.1 p.2 k) _)
theorem polar_geometric_cut (δ:Axis→V)(A:ℕ)(l g:ℝ)(p:V×Plane)(k:Fin 4)(d:ℝ):
 (∫⁻X in Pocket.awayBoost δ p k d,‖fullModel δ A l g X‖ₑ ∂siteMeasure V)=
 ∫⁻Y in polarAway δ p k d,‖model δ A l g Y‖ₑ ∂originalMeasure V:=by
  apply geometric_transport
  · apply measurableSet_le measurable_const
    exact measurable_rapidity.comp (((G_meas _).comp (measurable_pi_apply _)).inv)
  · apply measurableSet_le measurable_const
    exact measurable_rapidity.comp ((G_meas _).comp (frames_meas.comp ((measurable_pi_apply _).comp measurable_fst)))
  · intro Z;exact (congrArg (fun r:ℝ=>d ≤ r) (frame_invariant δ p k Z)).to_iff
#print axioms observable_law
#print axioms polar_geometric_cut
end LQG.Continuum.HanPolar
