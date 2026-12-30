import LQG.SpinFoam.BoosterMagneticProjection
import LQG.SpinFoam.PositiveCartanChamber
import LQG.SpinFoam.RadialHaarBochner

/-! Exact minimal-shell Lorentzian B₄ in normalized coherent tetrahedra:
a single real, absolutely defined Cartan integral after both SU₂ projections.
The four links have arbitrary fixed incident spins and shared Lorentz frame. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Edge Laplace LightlikePort Complex MeasureTheory Finset Set
open scoped ComplexConjugate ENNReal
noncomputable section

theorem compact_relative (γ:ℝ)(s:Spins)(X Y:Frame)(U V:Directions)(a b:SU2)(r:ℝ)
  (h:X⁻¹*Y=embed a*cartanFrame (2*r)*embed b):
    compactFour γ s X Y U V=boosterDensity γ (2*r) s U V:=by
  have rot(u v:SU2):fourLinks γ s X Y (rotateDirections u U) (rotateDirections v V)=
    fourLinks γ s (cartanFrame (-r)) (cartanFrame r) (rotateDirections (a⁻¹*u) U) (rotateDirections (b*v) V):=by
    unfold fourLinks;apply prod_congr rfl;intro i _
    unfold physicalFace;rw [midpoint_integral_exact X Y a b r h (ray_unit _) (reverse_is_unit (ray_unit _)) γ (s i),dual_inv,←ray_mul,←ray_mul]
    simp [rotateDirections,mul_assoc]
  rw [←midpoint_booster,compactFour,compactFour];simp_rw [rot]
  let F(u v:SU2):=fourLinks γ s (cartanFrame (-r)) (cartanFrame r) (rotateDirections u U) (rotateDirections v V)
  change (∫u:SU2,∫v:SU2,F (a⁻¹*u) (b*v) ∂H ∂H)=(∫u:SU2,∫v:SU2,F u v ∂H ∂H)
  simp_rw [integral_mul_left_eq_self (μ:=H) (F _) b]
  exact integral_mul_left_eq_self (μ:=H) (fun u=>∫v:SU2,F u v ∂H) a⁻¹

theorem physical_booster_radial (γ:ℝ)(s:Spins)(G:Frame)(U V:Directions):
    compactFour γ s 1 G U V=boosterDensity γ (groupRapidity G) s U V:=by
  obtain ⟨a,b,h⟩:=exists_positive_cartan G
  have r:2*(groupRapidity G/2)=groupRapidity G:=by ring
  have E:(1:Frame)⁻¹*G=embed a*cartanFrame (2*(groupRapidity G/2))*embed b:=by rw [inv_one,one_mul,r];exact h
  simpa only [r] using compact_relative γ s 1 G U V a b (groupRapidity G/2) E

theorem booster_meas(γ:ℝ)(s:Spins)(U V:Directions):Measurable (fun R:ℝ=>boosterDensity γ R s U V):=by
  unfold boosterDensity
  apply measurable_const.mul;apply Finset.measurable_fun_sum;intro p _
  apply Measurable.mul _ measurable_const;unfold muFour
  exact Finset.measurable_fun_prod _ (fun i _=>transfer_rapidity_meas γ (s i) (p i))

theorem boost_envelope(γ:ℝ)(s:Spins)(G:Frame)(U V:Directions):
    ‖compactFour γ s 1 G U V‖ ≤ (16*sphericalBound (coshDist G))^4:=by
  let C:ℝ:=(16*sphericalBound (coshDist G))^4
  have estimate(u v:SU2):‖fourLinks γ s 1 G (rotateDirections u U) (rotateDirections v V)‖≤C:=by
    unfold fourLinks;rw [norm_prod]
    have e(i:Fin 4):‖physicalFace γ (s i) 1 G (ray (rotateDirections u U i)) (reverseRay (ray (rotateDirections v V i)))‖ ≤ 16*sphericalBound (coshDist G):=by
      simpa using face_dimension_free γ (s i) 1 G (ray_unit _) (reverse_is_unit (ray_unit _))
    simpa [C] using (prod_le_prod₀ (s:=univ) (g:=fun _i:Fin 4=>16*sphericalBound (coshDist G)) (fun _ _=>norm_nonneg _) (fun i _=>e i))
  have row(u:SU2):‖∫v:SU2,fourLinks γ s 1 G (rotateDirections u U) (rotateDirections v V) ∂H‖≤C:=by
    simpa using norm_integral_le_of_norm_le_const (μ:=H) (Filter.Eventually.of_forall (estimate u))
  simpa [compactFour,C] using norm_integral_le_of_norm_le_const (μ:=H) (Filter.Eventually.of_forall row)

theorem physical_booster_integrable(γ:ℝ)(s:Spins)(U V:Directions): Integrable (fun G:Frame=>compactFour γ s 1 G U V) haarC:=by
  constructor
  · simp_rw [physical_booster_radial];exact ((booster_meas γ s U V).comp measurable_rapidity).aestronglyMeasurable
  rw [hasFiniteIntegral_iff_norm]
  let C:=ENNReal.ofReal ((16:ℝ)^4)
  have B:(∫⁻G,ENNReal.ofReal ‖compactFour γ s 1 G U V‖ ∂haarC) ≤ ∫⁻G:Frame,C*sphericalENN G^(4:ℝ) ∂haarC:=by
    apply lintegral_mono;intro G
    apply (ENNReal.ofReal_le_ofReal (boost_envelope γ s G U V)).trans_eq
    change ENNReal.ofReal ((16*sphericalBound (coshDist G))^4)=ENNReal.ofReal ((16:ℝ)^4)*(ENNReal.ofReal (sphericalBound (coshDist G)))^(4:ℝ)
    norm_cast;rw [mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (sphericalBound_pos G).le];norm_num
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at B
  exact B.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (radial_group_integrable (by norm_num)))

theorem physical_booster4(γ:ℝ)(s:Spins)(U V:Directions):
   (∫G:Frame,compactFour γ s 1 G U V ∂haarC)=
     (4*Real.pi^3:ℝ) • (∫R in Ioi (0:ℝ),(Real.sinh R^2:ℝ) • boosterDensity γ R s U V):=by
  calc _ = ∫G:Frame,boosterDensity γ (groupRapidity G) s U V ∂haarC:=integral_congr_ae (Filter.Eventually.of_forall (fun g=>physical_booster_radial γ s g U V))
       _ = _ :=complex_haar_radial (fun R=>boosterDensity γ R s U V) (booster_meas γ s U V)

#print axioms physical_booster_integrable
#print axioms physical_booster4
end
end LQG.SpinFoam.Magnetic
