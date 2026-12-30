import LQG.SpinFoam.OrbitalDensity

/-! The actual Lorentzian face at two arbitrary frames, after independent
right SU(2) rotations. The bound 4 (r/sinh r)/(n+1) retains the full boost
envelope. Integrals are genuine normalized Haar expectations, not pointwise
assertions about an individual aligned coherent face. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Laplace Edge LightlikePort
open Complex MeasureTheory Filter
noncomputable section

theorem independent_angular_average (γ:ℝ)(n:ℕ)(X Y:Frame){ξ χ:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq χ=1):
  (∫g:rotations,‖∫z:ℂ,chartDensity γ n X Y (act g.1.val ξ) (reverseRay (act g.2.val χ)) z‖ ∂rotationMeasure)
    ≤ (∫z:ℂ,pairMass X Y z)/denom n^2:=by
  let F(g:rotations)(z:ℂ):ℂ:=chartDensity γ n X Y (act g.1.val ξ) (reverseRay (act g.2.val χ)) z
  have meas:Measurable (Function.uncurry F):=by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      have rot (x:Spinor)(h:sizeSq x=1):Continuous (fun g:SU2=>act g.val x):=by
        have Z:=ray_cont.comp (continuous_id.mul (continuous_const (y:=lift x h)))
        change Continuous (fun g:SU2=>ray (g*lift x h)) at Z
        simpa only [ray_mul,ray_lift] using Z
      have xc:=((rot ξ hx).comp (continuous_fst (X:=SU2) (Y:=SU2)))
      have yc:=((rot χ hy).comp (continuous_snd (X:=SU2) (Y:=SU2)))
      simp only [F,chartDensity,eprlIntegrand,coherentKernel,angular,dual_inv]
      apply Continuous.div_const
      apply continuous_const.mul
      apply Continuous.pow
      apply Continuous.div_const
      apply Continuous.mul
      · unfold herm
        exact (continuous_const.mul xc.fst).add (continuous_const.mul xc.snd)
      · unfold herm
        exact ((Complex.continuous_conj.comp yc.fst).mul continuous_const).add ((Complex.continuous_conj.comp yc.snd).mul continuous_const)
    · intro g;exact chartDensity_measurable _ _ _ _ _ _
  have joint:Integrable (Function.uncurry F) (rotationMeasure.prod volume):=by
    apply ((frame_pair_integrable X Y).comp_snd rotationMeasure).mono' meas.aestronglyMeasurable
    apply Eventually.of_forall;intro ⟨g,z⟩
    rw [Function.uncurry_apply_pair]
    simp only [F,density_orbital]
    have af:=overlap_le_one (unitRay_norm (transport_ne_zero X (chart_ne z))) ((compact_size g.1 _).trans hx)
    have bf:=overlap_le_one (unitRay_norm (transport_ne_zero Y (chart_ne z))) ((compact_size g.2 _).trans hy)
    apply (mul_le_of_le_one_right (by positivity [pairMass_positive X Y z]) (pow_le_one₀ (norm_nonneg _) bf)).trans
    exact mul_le_of_le_one_right (pairMass_positive X Y z).le (pow_le_one₀ (norm_nonneg _) af)
  have av: (∫g,‖∫z,F g z‖ ∂rotationMeasure) ≤ ∫g,(∫z:ℂ,‖F g z‖) ∂rotationMeasure:=
    integral_mono joint.integral_prod_left.norm joint.norm.integral_prod_left (fun g=>norm_integral_le_integral_norm _)
  calc
    _ ≤ _ :=av
    _ = ∫z:ℂ,∫g,‖F g z‖ ∂rotationMeasure:=integral_integral_swap joint.norm
    _ ≤ ∫z:ℂ,pairMass X Y z/denom n^2:=integral_mono joint.norm.integral_prod_right
        ((frame_pair_integrable X Y).div_const _) (fun z=>density_averaged γ n X Y hx hy z)
    _ = _ := integral_div _ _

theorem orbital_face_bound (γ:ℝ)(n:ℕ)(X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    (∫g:rotations,‖physicalFace γ n (X*embed g.1) (Y*embed g.2) ξ η‖ ∂rotationMeasure) ≤
      magneticFactor n * sphericalBound (coshDist (X⁻¹*Y)) :=by
  have W:(n:ℂ)+1=↑((n:ℝ)+1):=by norm_cast
  have P:0 ≤ Real.pi⁻¹*((n:ℝ)+1):=by positivity
  simp only [physicalFace,absorb_endpoints,norm_mul,coherentPhase_norm,W,norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (independent_angular_average γ n X Y hx ((sizeSq_antipode _).trans hy)) P).trans_eq
  rw [frame_pair_radial_mass,magneticFactor]
  field_simp [Real.pi_ne_zero]

#print axioms independent_angular_average
#print axioms orbital_face_bound
end
end LQG.SpinFoam.Magnetic
