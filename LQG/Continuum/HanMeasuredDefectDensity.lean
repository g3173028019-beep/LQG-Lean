import LQG.Continuum.HanNormalizedConcentration
/-! Retain the same Lorentzian Haar-integrable majorant at every
plaquette, even where the normalized fundamental measured trace is bad.
An extensive number of genuinely marked faces gives an extensive
exponent without any probabilistic independence or a binomial count. -/
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket BoostRadial Angular CenterResidue HanFace
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem marked_density {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){c:ℝ}(hc:rate≤c){m:ℕ}(hm:1 ≤ m)(X:CubeStar.Field V)
 (M:Finset (V×Plane))(H:∀p∈M,|rows δ g p.1 p.2 X 0|≤c):
 ‖fullModel δ (3*m+1) (t^3/4) g X‖≤(2*momentBound*c^m)^M.card*siteCap δ X:=by
  classical
  let f(q:V×Plane):=‖faceIntegral (3*m+1) (t^3/4) (-g) (rawList δ q.1 q.2 X)‖
  let b(q:V×Plane):=major (rawList δ q.1 q.2 X)
  let u:=2*momentBound*c^m
  have W:‖fullModel δ (3*m+1) (t^3/4) g X‖=∏q:V×Plane,f q:=by
    rw [Fintype.prod_prod_type f];simp only [fullModel,microModel,norm_prod,full_local,f]
  have E(q:V×Plane):f q≤(if q∈M then u else 1)*b q:=by
    by_cases h:q∈M
    · rw [if_pos h]
      have B:‖mode (-g) 0 (rawList δ q.1 q.2 X)‖ ≤ c:=(origin_mode δ g q X).trans_le (H q h)
      simpa only [f,b,u,mul_comm (major _)] using retained_generic ht hm (-g) (rawList δ q.1 q.2 X) hc B
    · rw [if_neg h,one_mul];exact face_majorized _ (by omega) _ _ (band_switch ht).1 _
  rw [W,siteCap]
  have Q:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun q _=>show 0≤f q from norm_nonneg _) (fun q _=>E q)
  rw [Finset.prod_mul_distrib,←Finset.prod_filter] at Q
  simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const] using Q
def populated (δ:Axis→V)(g c:ℝ)(k:ℕ):Set (CubeStar.Field V):=
 ⋃M:{M:Finset (V×Plane)//Fintype.card V≤k*M.card},⋂i:M.val,offPeak δ g i.val c
theorem populated_meas (δ:Axis→V)(g c:ℝ)(k:ℕ):MeasurableSet (populated δ g c k):=
 MeasurableSet.iUnion (fun _=>MeasurableSet.iInter (fun _=>off_meas ..))
theorem populated_mass {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){c:ℝ}(hc:rate≤c){m:ℕ}(hm:1 ≤ m){r:ℝ}(r0:0≤r)(r1:r≤1)(k:ℕ)
 (fee:2*momentBound*c^m≤r^k):
 tailMass δ t g m (populated δ g c k)≤ENNReal.ofReal (r^(Fintype.card V))*capCost V:=by
  have u:0≤2*momentBound*c^m:=mul_nonneg (mul_nonneg (by norm_num) momentBound_nonneg) (pow_nonneg ((show 0≤rate by norm_num [rate,tilt]).trans hc) _)
  have bound(X:CubeStar.Field V)(h:X∈populated δ g c k):‖fullModel δ (3*m+1) (t^3/4) g X‖≤r^(Fintype.card V)*siteCap δ X:=by
    obtain ⟨M,T⟩:=Set.mem_iUnion.mp h
    have f:=(pow_le_pow_left₀ u fee M.val.card).trans ((pow_mul r k M.val.card).symm.le)
    have less:=pow_le_pow_of_le_one r0 r1 M.property
    exact (marked_density ht δ g hc hm X M.val (fun i hi=>Set.mem_iInter.mp T ⟨i,hi⟩)).trans (mul_le_mul_of_nonneg_right (f.trans less) (siteCap_nonneg δ X))
  unfold tailMass capCost
  calc _≤∫⁻X in populated δ g c k,ENNReal.ofReal (r^(Fintype.card V))*majorant X ∂siteMeasure V:=by
         apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (μ:=siteMeasure V) (populated_meas δ g c k)] with X h
         rw [←ofReal_norm,←original_cost δ X,←ENNReal.ofReal_mul (pow_nonneg r0 _)];exact ENNReal.ofReal_le_ofReal (bound X h)
       _≤∫⁻X,ENNReal.ofReal (r^(Fintype.card V))*majorant X ∂siteMeasure V:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
       _= _:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
#print axioms marked_density
#print axioms populated_mass
end LQG.Continuum.HanBulk
