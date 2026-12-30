import LQG.Continuum.HanUniformPocket
import LQG.Continuum.HanLatticeVacuumLimit
/-! Exponentially small absolute mass of a prescribed non-peaked
fundamental plaquette on the full seven-Lorentz-frames-per-site measure.
One strand remains reserved for the noncompact L¹ majorant. -/
noncomputable section
open Finset MeasureTheory Set
open scoped ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial Angular CenterResidue HanFace
variable {V:Type*}[Fintype V][AddCommGroup V]
def siteCap (δ:Axis→V)(X:CubeStar.Field V):ℝ:=∏p:V×Plane,major (rawList δ p.1 p.2 X)
theorem siteCap_nonneg (δ:Axis→V)(X:CubeStar.Field V):0 ≤ siteCap δ X:=
 Finset.prod_nonneg (fun p _=>(major_range _).1.le)
theorem original_cost (δ:Axis→V)(X:CubeStar.Field V):ENNReal.ofReal (siteCap δ X)=majorant X:=by
  rw [siteCap,ENNReal.ofReal_prod_of_nonneg (fun p _=>(major_range _).1.le)]
  rw [Fintype.prod_prod_type (fun p:V×Plane=>ENNReal.ofReal (major (rawList δ p.1 p.2 X)))];simp_rw [major_as_edges,inverse_list,corner_product]
  exact periodic_cover δ (fun v e=>edgeValue kernel (pin (X v)) e)
theorem origin_mode (δ:Axis→V)(g:ℝ)(p:V×Plane)(X:CubeStar.Field V):
 ‖mode (-g) 0 (rawList δ p.1 p.2 X)‖=|rows δ g p.1 p.2 X 0|:=by
  unfold mode;rw [HanPolar.half_word]
  change ‖readSpin δ p.1 p.2 (0+1) g (pinned X) 1‖=_
  rw [←rows_real δ g p.1 p.2 X 0,Complex.norm_real,Real.norm_eq_abs]
theorem offpeak_density {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(p:V×Plane){c:ℝ}(hc:rate ≤ c)
 (X:CubeStar.Field V)(away:|rows δ g p.1 p.2 X 0| ≤ c){m:ℕ}(hm:1 ≤ m):
 ‖fullModel δ (3*m+1) (t^3/4) g X‖ ≤ (2*momentBound*c^m)*siteCap δ X:=by
  classical
  let f(q:V×Plane):=‖faceIntegral (3*m+1) (t^3/4) (-g) (rawList δ q.1 q.2 X)‖
  let b(q:V×Plane):=major (rawList δ q.1 q.2 X)
  have one:f p ≤ (2*momentBound*c^m)*b p:=by
    have B:‖mode (-g) 0 (rawList δ p.1 p.2 X)‖ ≤ c:=(origin_mode δ g p X).trans_le away
    simpa only [f,b,mul_comm (major _)] using retained_generic ht hm (-g) (rawList δ p.1 p.2 X) hc B
  have other(q:V×Plane):f q ≤ b q:=face_majorized _ (by omega) _ _ (band_switch ht).1 _
  have non(q:V×Plane):0 ≤ f q:=norm_nonneg _
  have W:‖fullModel δ (3*m+1) (t^3/4) g X‖=∏q:V×Plane,f q:=by
    rw [Fintype.prod_prod_type f];simp only [fullModel,microModel,norm_prod,full_local,f]
  rw [W,siteCap];change (∏q:V×Plane,f q) ≤ _*∏q:V×Plane,b q
  rw [←prod_erase_mul univ f (mem_univ p),←prod_erase_mul univ b (mem_univ p)]
  have zero:0 ≤ 2*momentBound*c^m:=by
    have ch:0 ≤ c:=(show 0 ≤ rate by norm_num [rate,tilt]).trans hc
    exact mul_nonneg (mul_nonneg (by norm_num) momentBound_nonneg) (pow_nonneg ch m)
  calc _ ≤ (∏q∈univ.erase p,b q)*((2*momentBound*c^m)*b p):=
       mul_le_mul (Finset.prod_le_prod₀ (fun q _=>non q) (fun q _=>other q)) one (non p) (prod_nonneg (fun q _=>(major_range _).1.le))
       _=_:=by ring
def offPeak (δ:Axis→V)(g:ℝ)(p:V×Plane)(c:ℝ):Set (CubeStar.Field V):={X | |rows δ g p.1 p.2 X 0| ≤ c}
theorem off_meas (δ:Axis→V)(g:ℝ)(p:V×Plane)(c:ℝ):MeasurableSet (offPeak δ g p c):=
 measurableSet_le (rows_cont δ g p.1 p.2 0).abs.measurable measurable_const
def tailMass (δ:Axis→V)(t g:ℝ)(m:ℕ)(E:Set (CubeStar.Field V)):ℝ≥0∞:=
 ∫⁻X in E,‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ ∂siteMeasure V
def capCost (V:Type*)[Fintype V]:ℝ≥0∞:=∫⁻X,majorant X ∂siteMeasure V
theorem capCost_lt:capCost V<⊤:=by
  unfold capCost majorant siteMeasure;rw [repeated_sites starHaar (star kernel) star_meas]
  exact ENNReal.pow_lt_top finite_seven_frames
theorem off_integral {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(p:V×Plane){c:ℝ}(hc:rate ≤ c){m:ℕ}(hm:1 ≤ m):
 tailMass δ t g m (offPeak δ g p c) ≤ ENNReal.ofReal (2*momentBound*c^m)*capCost V:=by
  let E:=offPeak δ g p c
  let z:=ENNReal.ofReal (2*momentBound*c^m)
  have zpos:0 ≤ 2*momentBound*c^m:=mul_nonneg (mul_nonneg (by norm_num) momentBound_nonneg) (pow_nonneg ((show 0 ≤ rate by norm_num [rate,tilt]).trans hc) m)
  calc _ ≤ ∫⁻X in E,z*majorant X ∂siteMeasure V:=by
         apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (μ:=siteMeasure V) (off_meas δ g p c)] with X hx
         change ‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ ≤ _
         rw [←ofReal_norm,←original_cost δ X,show z=ENNReal.ofReal (2*momentBound*c^m) by rfl,←ENNReal.ofReal_mul zpos]
         exact ENNReal.ofReal_le_ofReal (offpeak_density ht δ g p hc X hx hm)
       _ ≤ ∫⁻X,z*majorant X ∂siteMeasure V:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
       _=_:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
#print axioms offpeak_density
#print axioms off_integral
end LQG.Continuum.Pocket

