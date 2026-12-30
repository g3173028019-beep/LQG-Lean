import LQG.SpinFoam.FullShiftedReggeVertex
import LQG.SpinFoam.ShiftedRepresentationWeight
/-! Absolute convergence and the exact canonical Haar normalization for a
vertex with independently shifted principal representation labels. The
m-dependent Barrett face phase has been reinstated. It tends to its
unshifted value with no assumption of cancellation between branches. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Finset Filter MeasureTheory GroupHessian CriticalConfiguration Laplace
open scoped Topology
noncomputable section
lemma arbitrary_face_converges(D:Boundary)(k:Face→ℝ):Integrable (fun G=>∏e,propagator (k e) D G e) gaugeHaar:=by
  apply (gammaEnvelope_integrable D).mono' (Finset.measurable_prod univ (fun e _=>propagator_measurable (k e) D e)).aestronglyMeasurable
  apply ae_of_all;intro G
  simp only [gammaEnvelope,norm_prod,←prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _);intro e _
  rw [←groupFace_fixed 0 (zeroBoundary D) G e,zero_face_modulus 0 (zeroBoundary D) _ e rfl]
  simpa only [fixLast_eq_gauge] using face_norm_general_bound (k e) D G e
lemma model_conversion {γ:ℝ}(S:GramSector γ)(δ:Face→ℝ)(m cross:ℕ):
    modelAmplitude γ δ (labelData S.D) m cross=(-1)^cross*haarConversion⁻¹*(weightRatio γ δ S.D.twoSpin m*S.movingOriginal δ m):=by
  let F:=fun G:FourFrames=>∏e:Face,propagator (effective γ (δ e) (S.D.twoSpin e) m) (scaledBoundary (labelData S.D) m) G e
  have q:=exchange_gauge.integral_comp' F
  have each(G:FourFrames):F (exchange G)=weightRatio γ δ S.D.twoSpin m*(spinFactors γ S.D.twoSpin m*bare4 S.D (drifting S.labels δ m) m G):=normalized_prod _ _ _ S.pos m G
  simp_rw [each] at q;rw [integral_const_mul,integral_const_mul] at q
  unfold GramSector.movingOriginal;rw [normalized_four,integral_smul_measure,Complex.real_smul]
  change (-1:ℂ)^cross*(∫G,F G ∂gaugeHaar)=_;rw [←q];change _=(-1:ℂ)^cross*haarConversion⁻¹*(_*(_*(haarConversion*_)))
  field_simp [haarConversion_ne] <;>ring
lemma multiply_bounded{u v z:ℕ→ℂ}(L:Tendsto (fun m=>u m-v m) atTop (𝓝 0))(Z:Tendsto z atTop (𝓝 1)){C:ℝ}(bd:∀m,‖v m‖≤C):
    Tendsto (fun m=>z m*u m-v m) atTop (𝓝 0):=by
  have E:=Z.mul L;rw [mul_zero] at E
  have D:Tendsto (fun m=>z m-1) atTop (𝓝 0):=tendsto_sub_nhds_zero_iff.mpr Z
  have H:Tendsto (fun m=>(z m-1)*v m) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero] at D ⊢
    have aux:Tendsto (fun m=>‖z m-1‖*C) atTop (𝓝 0):=by simpa only [zero_mul] using D.mul_const C
    exact squeeze_zero (fun _=>norm_nonneg _) (fun m=>by simpa only [norm_mul] using mul_le_mul_of_nonneg_left (bd m) (norm_nonneg (z m-1))) aux
  apply (show Tendsto (fun m=>z m*(u m-v m)+(z m-1)*v m) atTop (𝓝 0) by simpa only [add_zero] using E.add H).congr'
  filter_upwards with m;ring
lemma canonical_shifted {γ:ℝ}(S:GramSector γ)(cross:ℕ):
    ∃c:Bool→ℂ,(∀o,c o≠0) ∧ ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*modelAmplitude γ δ (labelData S.D) m cross-
      16*((S.phase false)^m*S.branchInsertion false δ*c false+(S.phase true)^m*S.branchInsertion true δ*c true)) atTop (𝓝 0):=by
  obtain ⟨a,H,L⟩:=S.simultaneous_pair
  let B(o:Bool):=(S.config o).fresnelWeight γ (a o)
  let k:ℂ:=(-1:ℂ)^cross*haarConversion⁻¹
  have kn:k≠0:=mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero haarConversion_ne)
  refine ⟨fun o=>k*B o,fun o=>mul_ne_zero kn (H o).2.2,?_⟩;intro δ
  let w(o:Bool)(m:ℕ):ℂ:=(S.phase o)^m*(S.branchInsertion o δ*B o)
  have N(o:Bool)(m:ℕ):‖w o m‖=‖B o‖:=by
    have a:‖S.phase o‖=1:=(S.config o).phase_unit S.labels
    have b:‖S.branchInsertion o δ‖=1:=Complex.norm_exp_ofReal_mul_I _
    simp only [w,norm_mul,norm_pow,a,b,one_pow,one_mul]
  have b(m:ℕ):‖(16:ℂ)*(w false m+w true m)‖ ≤ ‖(16:ℂ)‖*(‖B false‖+‖B true‖):=by
    rw [norm_mul];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);exact (norm_add_le ..).trans_eq (by rw [N,N])
  have r:=multiply_bounded (L δ) (ratio_tends γ δ S.D.twoSpin) b
  have h:=r.const_mul k;rw [mul_zero] at h;apply h.congr';filter_upwards with m
  rw [model_conversion];unfold k B;ring
#print axioms canonical_shifted
#print axioms arbitrary_face_converges
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
