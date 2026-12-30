import LQG.SpinFoam.VertexRadialBound
import LQG.SpinFoam.RepairMagneticHilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Original collision/infinity estimate of global-schatten-bound.md.
Instead of cells and the two K4 tree paths, use the already-proved
actual K5 five-star Haar Hölder inequality directly on a singular
spherical majorant. Its power 5/2 is BELOW the dimension-three
collision threshold, and ABOVE the infinity threshold. This gives
the same complete noncompact integration with all clusters included. -/
namespace LQG.SpinFoam
open MeasureTheory Set Real LightlikePort Finset
open scoped ENNReal
noncomputable section

def collisionFactor (r : ℝ) : ℝ := 1+if r≤1 then 1/r else 0
def collisionWeight (p r : ℝ) : ℝ := radialWeight p r * collisionFactor r ^ p

lemma collision_nonneg (p : ℝ) {r : ℝ} (hr : 0<r) : 0≤collisionWeight p r := by
  unfold collisionWeight radialWeight collisionFactor
  apply mul_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg (div_pos hr (sinh_pos_iff.mpr hr)).le _))
  split_ifs <;> apply rpow_nonneg <;> positivity

lemma collisionFactor_meas : Measurable collisionFactor := by
  unfold collisionFactor
  exact measurable_const.add (Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop) measurable_const)

lemma radialWeight_le_sq {p r : ℝ} (hp : 2≤p) (hr : 0<r) :
    radialWeight p r ≤ r^2 := by
  have hs : 0<sinh r := sinh_pos_iff.mpr hr
  have hsr : r≤sinh r := self_le_sinh_iff.mpr hr.le
  unfold radialWeight
  have h : sinh r ^ 2 * (r/sinh r)^p = r^p * sinh r ^ (2-p) := by
    rw [div_rpow hr.le hs.le, div_eq_mul_inv,← rpow_neg hs.le]
    rw [mul_left_comm, show (sinh r)^2 = (sinh r)^((2:ℕ):ℝ) by norm_num]
    rw [←rpow_add hs]
    norm_num [sub_eq_add_neg]
  rw [h]
  apply (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hr hsr (by linarith : 2-p≤0))
      (rpow_nonneg hr.le _)).trans_eq
  rw [←rpow_add hr,show p+(2-p)=2 by ring,Real.rpow_two]

lemma collision_near {p r : ℝ} (hp : 2≤p) (hr : 0<r) (hR : r≤1) :
    collisionWeight p r ≤ 2^p * r^(2-p) := by
  have hJ : 0≤collisionFactor r := by unfold collisionFactor; rw [if_pos hR]; positivity
  have hJ' : collisionFactor r ≤ 2/r := by
    unfold collisionFactor
    rw [if_pos hR]
    apply (le_div_iff₀ hr).2
    field_simp [hr.ne'] 
    nlinarith
  unfold collisionWeight
  apply (mul_le_mul (radialWeight_le_sq hp hr)
    (rpow_le_rpow hJ hJ' (by linarith : 0≤p))
    (rpow_nonneg hJ _) (sq_nonneg r)).trans_eq
  rw [div_rpow (by norm_num : 0≤(2:ℝ)) hr.le, div_eq_mul_inv, ←rpow_neg hr.le]
  rw [mul_left_comm,← Real.rpow_two,←Real.rpow_add hr]
  ring_nf

/-- The physical radial measure sinh² r with the real HS collision
singularity. Both collision and infinity integrable for 2<p<3. -/
theorem collision_radial_integrable {p : ℝ} (hp : 2<p) (hp' : p<3) :
    IntegrableOn (collisionWeight p) (Ioi 0) := by
  have hm : Measurable (collisionWeight p) := by
    unfold collisionWeight
    have h1 : Measurable (radialWeight p) := by unfold radialWeight; fun_prop
    have h2 : Measurable (fun r : ℝ=>r^p) :=
      (continuous_id.rpow_const (fun _=>Or.inr (by linarith : 0≤p))).measurable
    exact h1.mul (h2.comp collisionFactor_meas)
  have near : IntegrableOn (collisionWeight p) (Ioc 0 1) := by
    have hq : IntegrableOn (fun r : ℝ=>r^(2-p)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by linarith : -1<2-p)).1
    refine (hq.const_mul (2^p)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (collision_nonneg p hr.1)]
    exact collision_near hp.le hr.1 hr.2
  have far : IntegrableOn (collisionWeight p) (Ioi 1) := by
    apply (radial_Lp_integrable hp).mono_set (Ioi_subset_Ioi zero_le_one) |>.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    have hh : ¬ r≤1 := not_le_of_gt hr
    simp [collisionWeight,collisionFactor,hh]
  apply (near.union far).mono_set
  intro r hr
  by_cases h:r≤1
  · exact Or.inl ⟨hr,h⟩
  · exact Or.inr (lt_of_not_ge h)

def sphericalCollision (g : Frame) : ℝ≥0∞ :=
  ENNReal.ofReal (sphericalBound (coshDist g) * collisionFactor (Real.arcosh (coshDist g)))

private lemma arcosh_measurable : Measurable Real.arcosh := by unfold Real.arcosh; fun_prop

lemma sphericalCollision_measurable : Measurable sphericalCollision :=
  ENNReal.measurable_ofReal.comp
    ((sphericalBound_measurable.comp continuous_coshDist.measurable).mul
     (collisionFactor_meas.comp (arcosh_measurable.comp continuous_coshDist.measurable)))

lemma sphericalCollision_inv (g : Frame) : sphericalCollision g⁻¹=sphericalCollision g := by
  unfold sphericalCollision
  rw [inv_coshDist]

/-- Genuine SL₂(C) group measure, not a postulated polar measure. -/
theorem spherical_collision_Lp {p : ℝ} (hp : 2<p) (hp' : p<3) :
    (∫⁻ g,sphericalCollision g ^ p ∂haarC) < ⊤ := by
  let Φ := fun t : ℝ =>
    ENNReal.ofReal (sphericalBound t * collisionFactor (Real.arcosh t))^p
  have hΦ : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp (sphericalBound_measurable.mul
      (collisionFactor_meas.comp arcosh_measurable))).pow_const p
  change (∫⁻ g,Φ (coshDist g) ∂haarC)<⊤
  rw [lintegral_coshDist_sinh hΦ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have he (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      ENNReal.ofReal (sinh r^2)*Φ (cosh r) = ENNReal.ofReal (collisionWeight p r) := by
    have hr' : 0<r := hr
    have hJ : 0<collisionFactor r := by
      unfold collisionFactor; split_ifs <;> positivity
    have hφ : 0<r/sinh r := div_pos hr' (sinh_pos_iff.mpr hr')
    simp only [Φ,sphericalBound,Real.arcosh_cosh hr'.le,if_neg hr'.ne']
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hφ hJ), ←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold collisionWeight radialWeight
    rw [Real.mul_rpow hφ.le hJ.le]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  exact (hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact collision_nonneg p hr)).mp (collision_radial_integrable hp hp').hasFiniteIntegral

/-- All ten links of the real gauge-fixed 4-simplex, including the
six colliding internal links and four exterior ones. Positivity of
this dominating integral is not claimed for the original signed foam. -/
theorem full_collision_Haar_finite :
    (∫⁻ G,linkProd (fun a b=>sphericalCollision ((gauge G a)⁻¹*gauge G b)) ∂haar4)<⊤ :=
  (lintegral_linkProd_le sphericalCollision_measurable sphericalCollision_inv).trans_lt
    (ENNReal.pow_lt_top (spherical_collision_Lp (show (2:ℝ)<5/2 by norm_num) (by norm_num)))

#print axioms collision_radial_integrable
#print axioms spherical_collision_Lp
#print axioms full_collision_Haar_finite
end
end LQG.SpinFoam
