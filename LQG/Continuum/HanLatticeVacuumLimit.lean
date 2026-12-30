import LQG.Continuum.LatticeEscape
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Unrescaled large-cap limit of the finite four-torus amplitude for Han
arXiv:2612.40411v1, with identity-normalized nonempty face sums and the
specified condensation fugacity band. The limit is in L¹ of the *joint*
noncompact gauge-fixed Haar field. No thermodynamic or nontrivial rescaled
measure limit follows. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam
variable {V:Type*}[Fintype V][AddCommGroup V]
def majorant (x:Field V):ℝ≥0∞:=∏v:V,star kernel (x v)
theorem majorant_le_one (x:Field V):majorant x≤1:=by
  have K:∀g,kernel g≤1:=by
    intro g;change ENNReal.ofReal (min 1 _)≤1
    exact_mod_cast ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (32/(1+LightlikePort.coshDist g)))
  apply Finset.prod_le_one;intro v _
  exact Finset.prod_le_one (fun e _=>K _)
theorem majorant_L1:Integrable (fun x:Field V=>(majorant x).toReal) (siteMeasure V):=by
  apply integrable_toReal_of_lintegral_ne_top
  · apply Measurable.aemeasurable
    exact Finset.measurable_prod _ (fun v _=>star_meas.comp (measurable_pi_apply v))
  · unfold majorant siteMeasure
    rw [repeated_sites starHaar (star kernel) star_meas]
    exact (ENNReal.pow_lt_top finite_seven_frames).ne
theorem norm_bound {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(x:Field V){m:ℕ}(hm:1 ≤ m):
 ‖amplitude δ (3*m+1) (t^3/4) g x‖ ≤ (majorant x).toReal:=by
  have T:majorant x≠⊤:=(lt_of_le_of_lt (majorant_le_one x) ENNReal.one_lt_top).ne
  simpa only [toReal_eNorm] using ENNReal.toReal_mono T (lattice_bound δ (3*m+1) (by omega) _ _ (band_switch ht).1 x)
/-- Absolute mass tends to zero rather than merely a cancellation of phases. -/
theorem vacuum_L1_zero {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ):
 Tendsto (fun m:ℕ=>∫ x,‖amplitude δ (3*m+1) (t^3/4) g x‖ ∂siteMeasure V) atTop (𝓝 0):=by
  have H:=tendsto_integral_filter_of_dominated_convergence
    (F:=fun (m:ℕ)(x:Field V)=>‖amplitude δ (3*m+1) (t^3/4) g x‖) (f:=fun _=>0) (μ:=siteMeasure V)
    (fun x=>(majorant x).toReal)
    (Eventually.of_forall fun m=>(lattice_meas δ _ _ g).norm.aestronglyMeasurable)
    (show ∀ᶠ m:ℕ in atTop,∀ᵐ x:Field V ∂siteMeasure V,‖‖amplitude δ (3*m+1) (t^3/4) g x‖‖≤(majorant x).toReal from
      (eventually_ge_atTop 1).mono fun m hm=>Eventually.of_forall fun x=>by simpa using norm_bound ht δ g x hm)
    majorant_L1 (field_zero ht δ g)
  simpa only [integral_zero] using H
/-- Every uniformly bounded probe, even one depending on the cutoff,
vanishes after insertion. No probability-law normalization is implicit. -/
theorem bounded_probe_zero {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(O:ℕ→Field V→ℂ)
 (h:∀m x,‖O m x‖≤1):
 Tendsto (fun m:ℕ=>∫ x,O m x*amplitude δ (3*m+1) (t^3/4) g x ∂siteMeasure V) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (vacuum_L1_zero ht δ g)
  filter_upwards [eventually_ge_atTop 1] with m hm
  let A:=amplitude δ (3*m+1) (t^3/4) g
  have M:Integrable A (siteMeasure V):=finite_periodic_haar δ _ (by omega) _ _ (band_switch ht).1
  have b(x):‖O m x*A x‖≤‖A x‖:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right (h m x) (norm_nonneg _)).trans_eq (one_mul _)
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun x=>norm_nonneg _) M.norm (Eventually.of_forall b))
theorem torus_unrescaled {t:ℝ}(ht:t∈band)(N:ℕ)[NeZero N](g:ℝ):
 Tendsto (fun m:ℕ=>∫ x,amplitude (step N) (3*m+1) (t^3/4) g x ∂siteMeasure (Torus N)) atTop (𝓝 0):=by
  simpa using bounded_probe_zero ht (step N) g (fun _ _=>1) (by simp)
#print axioms vacuum_L1_zero
#print axioms bounded_probe_zero
#print axioms torus_unrescaled
end LQG.Continuum.CubeStar
