import LQG.Continuum.RetainedStrand
import LQG.Continuum.HanLatticeVacuumLimit
/-! A single cutoff-dependent local Haar mass controls every lattice
size. This is per-site domination, not factorization of the true faces. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ENNReal
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam LQG.SpinFoam.LightlikePort
def radialDiscount (u:ℝ):ℝ:=max (1-(2/3)*(u-1)/(u+1)) CenterResidue.rate
theorem discount_correct (G:Frame):radialDiscount (coshDist G)=dampingWord (rDist G):=by
  let u:=coshDist G
  let r:=rDist G/2
  have hu:1 ≤ u:=coshDist_at_least_one G
  have K:cosh (2*r)=u:=by
    rw [show 2*r=rDist G by dsimp [r];ring];exact cosh_arcosh hu
  rw [cosh_two_mul] at K
  have S:sinh r^2=(u-1)/2:=by linarith [cosh_sq_sub_sinh_sq r]
  unfold radialDiscount dampingWord
  congr 1
  change (1-(2/3)*(u-1)/(u+1))=1-(2/3)*(sinh r^2/(1+sinh r^2))
  rw [S];field_simp [show u+1≠0 by linarith,show 1+(u-1)/2≠0 by linarith];ring
def discount (m:ℕ)(y:Config):ℝ≥0∞:=ENNReal.ofReal ((2*Angular.momentBound)*(radialDiscount (coshDist (y 1)))^m)
def cappedStar (m:ℕ)(y:Config):ℝ≥0∞:=star kernel y*discount m y
def siteCost (m:ℕ):ℝ≥0∞:=∫⁻y,cappedStar m y ∂starHaar
theorem discount_meas (m:ℕ):Measurable (discount m):=by
  unfold discount radialDiscount
  have M:Measurable (fun y:Config=>coshDist (y 1)):=continuous_coshDist.measurable.comp (measurable_pi_apply 1)
  fun_prop
theorem discount_range (G:Frame):0 ≤ radialDiscount (coshDist G) ∧ radialDiscount (coshDist G) ≤ 1:=by
  rw [discount_correct];exact ⟨(cap_range _).1.le.trans (le_max_left _ _),max_le (cap_range _).2 (by norm_num [CenterResidue.rate,tilt])⟩
theorem capped_meas (m:ℕ):Measurable (cappedStar m):=star_meas.mul (discount_meas m)
theorem local_cost_zero:Tendsto siteCost atTop (𝓝 0):=by
  let C:=ENNReal.ofReal (2*Angular.momentBound)
  have S(y:Config):star kernel y≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply prod_le_one;intro e _
    change ENNReal.ofReal (min 1 _) ≤ 1
    exact_mod_cast ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (32/(1+coshDist _)))
  have T:=@tendsto_lintegral_of_dominated_convergence Config _ starHaar (cappedStar) (fun _=>0)
    (fun y=>star kernel y*C) capped_meas
    (fun m=>Eventually.of_forall fun y=>by
      apply mul_le_mul' le_rfl;apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) Angular.momentBound_nonneg)
        (pow_le_one₀ (discount_range _).1 (discount_range _).2))
    (by rw [lintegral_mul_const C star_meas]
        exact ENNReal.mul_ne_top finite_seven_frames.ne ENNReal.ofReal_ne_top)
    (by
      filter_upwards [coordinate_ae (I:=Fin 7) haarC 1 (fun G=>1<coshDist G) noncompact_ae] with y H
      have h:radialDiscount (coshDist (y 1))<1:=by rw [discount_correct];exact damping_lt_one (ne_of_gt (Real.arcosh_pos H))
      have r:=tendsto_pow_atTop_nhds_zero_of_lt_one (discount_range (y 1)).1 h
      have rr:Tendsto (fun m:ℕ=>discount m y) atTop (𝓝 0):=by
        simpa only [discount,Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (r.const_mul (2*Angular.momentBound))
      simpa only [cappedStar,mul_zero] using (ENNReal.Tendsto.const_mul rr (Or.inr (S y))))
  change Tendsto (fun m:ℕ=>∫⁻y:Config,cappedStar m y ∂starHaar) atTop (𝓝 0)
  simpa only [lintegral_zero] using T
#print axioms local_cost_zero
end LQG.Continuum.CubeStar
