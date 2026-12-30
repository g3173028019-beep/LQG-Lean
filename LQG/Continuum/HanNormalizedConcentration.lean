import LQG.Continuum.HanOffPeakMass
import LQG.Continuum.HanVacuumLowerRate
/-! Exponential concentration of the *normalized* absolute microscopic Han
measure on every fixed finite lattice. No Gaussian saddle, positive signed
partition, refinement limit, or uniformity in box size is assumed. -/
noncomputable section
open Finset MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet Angular CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
def absProbability (δ:Axis→V)(t g:ℝ)(m:ℕ)(E:Set (CubeStar.Field V)):ℝ:=
 (tailMass δ t g m E).toReal/(absMass δ t g m).toReal
theorem mass_finite {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):absMass δ t g m<⊤:=by
  rw [absMass,microscopic_polar δ (3*m+1) (t^3/4) g (f:=fun z:ℂ=>‖z‖ₑ) measurable_enorm]
  exact source_mass_finite _ (by omega) (band_switch ht).1 _
theorem restricted_finite {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)(E:Set (CubeStar.Field V)):
 tailMass δ t g m E<⊤:=
 (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)).trans_lt (mass_finite ht δ g hm)
theorem subset_probability {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m){A B:Set (CubeStar.Field V)}(h:A⊆B):
 absProbability δ t g m A ≤ absProbability δ t g m B:=by
  unfold absProbability
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (restricted_finite ht δ g hm B).ne (lintegral_mono_set h)) ENNReal.toReal_nonneg
theorem peaked_condensation {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(p:V×Plane){c:ℝ}(c1:c<1):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m (offPeak δ g p c) ≤ B*r^m:=by
  let q:=max rate c
  have qp:0<q:=(by norm_num [rate,tilt]:0<rate).trans_le (le_max_left ..)
  have q1:q<1:=max_lt (by norm_num [rate,tilt]) c1
  let s:ℝ:=(1+q)/2
  have sp:0<s:=by dsimp [s];positivity
  have qs:q<s:=by dsimp [s];linarith
  have s1:s<1:=by dsimp [s];linarith
  obtain ⟨C,cp,L⟩:=vacuum_subexponential ht δ g sp s1
  let K:=2*momentBound*(capCost V).toReal
  have kp:0 ≤ K:=mul_nonneg (mul_nonneg (by norm_num) momentBound_nonneg) ENNReal.toReal_nonneg
  refine ⟨K/C,q/s,by positivity,div_pos qp sp,(div_lt_one sp).mpr qs,?_⟩;intro m hm
  have M:=L m hm
  have Z:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne M
  rw [ENNReal.toReal_ofReal (mul_nonneg cp.le (pow_nonneg sp.le _))] at Z
  have h:=off_integral ht δ g p (le_max_left rate c) hm
  have bfin:ENNReal.ofReal (2*momentBound*q^m)*capCost V≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top capCost_lt.ne
  have U:=ENNReal.toReal_mono bfin h
  have ap:0 ≤ 2*momentBound*q^m:=mul_nonneg (mul_nonneg (by norm_num) momentBound_nonneg) (pow_nonneg qp.le _)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ap] at U
  have H:(tailMass δ t g m (offPeak δ g p q)).toReal ≤ K*q^m:=U.trans_eq (by dsimp [K];ring)
  apply (subset_probability ht δ g hm (A:=offPeak δ g p c) (B:=offPeak δ g p q) (fun X hx=>(show |rows δ g p.1 p.2 X 0| ≤ c from hx).trans (le_max_right rate c))).trans
  unfold absProbability
  calc _ ≤ (K*q^m)/(C*s^m):=div_le_div₀ (mul_nonneg kp (pow_nonneg qp.le _)) H (mul_pos cp (pow_pos sp _)) Z
       _= (K/C)*(q^m/s^m):=(div_mul_div_comm K C (q^m) (s^m)).symm
       _=_:=congrArg (fun z:ℝ=>(K/C)*z) (div_pow q s m).symm
theorem absolute_peak_limit {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(p:V×Plane){c:ℝ}(c1:c<1):
 Tendsto (fun m:ℕ=>absProbability δ t g m (offPeak δ g p c)) atTop (𝓝 0):=by
  obtain ⟨B,r,_,rp,r1,Q⟩:=peaked_condensation ht δ g p c1
  apply squeeze_zero' (Eventually.of_forall (fun m=>div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    ((eventually_ge_atTop 1).mono (fun m hm=>Q m hm))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul B
#print axioms peaked_condensation
#print axioms absolute_peak_limit
end LQG.Continuum.Pocket


