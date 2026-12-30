import LQG.SpinFoam.RepairScreenedMinimalAngular
import LQG.SpinFoam.RepairScreenedActualProjection
import LQG.SpinFoam.RepairScreenedForm
import LQG.SpinFoam.RepairScreenedGroupConvolution
import LQG.SpinFoam.RepairActualGreenLowestTrace

namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory Set LightlikePort Edge Real Laplace
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open scoped InnerProductSpace Matrix ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6000

lemma screen_at_identity (n:ℕ)(γ:ℝ)(i:MagIx n):
    translatedMagnetic n γ 1 i=minimalMagnetic n (γ*((n:ℝ)/2)) i := by
  exact screenU_one n γ _

lemma screen_minimal_transport (n:ℕ)(γ:ℝ)(i:MagIx n):
    planeToCompact n (γ*((n:ℝ)/2)) (translatedMagnetic n γ 1 i)=state (typeColumn n 0 i) := by
  rw [screen_at_identity,←actual_higherState_base]
  exact actual_selected_transport _ _ _

/-- Compact angular averaging of the actual projected vector against
every true translated minimal magnetic column. -/
theorem screened_projection_angular (n:ℕ)(γ r:ℝ)(v:L2C):
    (∫ U:SU2, screenEnergy n γ (embed U*cartanFrame r) (screenP n γ v) ∂H)=
      screenEnergy n γ 1 v *
      (∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i))/((n:ℝ)+1) := by
  let p:=γ*((n:ℝ)/2)
  let c:MagIx n→ℂ:=fun i=>⟪translatedMagnetic n γ 1 i,v⟫_ℂ
  let a:L2C:=screenP n γ v
  let w(k:MagIx n):Hilbert:=planeToCompact n p (translatedMagnetic n γ (cartanFrame r) k)
  have hc : planeToCompact n p a=∑ i:MagIx n,c i • state (typeColumn n 0 i) := by
    unfold a screenP actualMagneticProjector
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    change c i • planeToCompact n (γ*((n:ℝ)/2)) (translatedMagnetic n γ 1 i) = _
    rw [screen_minimal_transport]
  have e (U:SU2) (k:MagIx n):
      ‖⟪translatedMagnetic n γ (embed U*cartanFrame r) k,a⟫_ℂ‖^2=
      ‖⟪leftK U⁻¹ (planeToCompact n p a),w k⟫_ℂ‖^2:=by
    have cov : translatedMagnetic n γ (embed U*cartanFrame r) k=
        screenU n γ (embed U) (translatedMagnetic n γ (cartanFrame r) k) := by
      exact screenU_mul n γ _ _ _
    have h := screenU_inner n γ (embed U) (translatedMagnetic n γ (cartanFrame r) k)
      (screenU n γ (embed U)⁻¹ a)
    rw [screenU_inv] at h
    rw [cov,h,norm_inner_symm]
    rw [←(planeToCompact n p).inner_map_map]
    have he : screenU n γ (embed U)⁻¹ a=screenU n γ (embed U⁻¹) a:=by
      change screenU n γ (SL2C.ofSU2 U)⁻¹ a=screenU n γ (SL2C.ofSU2 U⁻¹) a
      rw [map_inv]
    rw [he]
    unfold screenU
    rw [actual_compact_rotation_bridge]
  have hInt(k:MagIx n):Integrable (fun U:SU2=>‖⟪translatedMagnetic n γ (embed U*cartanFrame r) k,a⟫_ℂ‖^2) H:=by
    apply Integrable.mono' (integrable_const (‖a‖^2))
    · exact ((((screen_coefficient_meas n γ k a).comp
        (SL2C.continuous_ofSU2.measurable.mul measurable_const)).norm.pow_const 2)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro U
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (single_le_sum (fun i _=>sq_nonneg ‖⟪translatedMagnetic n γ (embed U*cartanFrame r) i,a⟫_ℂ‖) (mem_univ k)).trans
        (screenEnergy_bound n γ _ a)
  change (∫ U:SU2,∑ k:MagIx n,‖⟪translatedMagnetic n γ (embed U*cartanFrame r) k,a⟫_ℂ‖^2 ∂H)=_
  rw [integral_finsetSum _ (fun k _=>hInt k)]
  have hI(k:MagIx n) :
      (∫ U:SU2,‖⟪translatedMagnetic n γ (embed U*cartanFrame r) k,a⟫_ℂ‖^2 ∂H)=
      (∑ i,‖c i‖^2)*(∑ i:MagIx n,‖⟪state (typeColumn n 0 i),w k⟫_ℂ‖^2)/((n+1:ℕ):ℝ):=by
    simp_rw [e]
    rw [integral_inv_eq_self (fun U:SU2=>‖⟪leftK U (planeToCompact n p a),w k⟫_ℂ‖^2) H,hc]
    exact screened_minimal_angular n c (w k)
  simp_rw [hI]
  have hread (k i:MagIx n):
      ‖⟪state (typeColumn n 0 i),w k⟫_ℂ‖^2=
        ‖⟪translatedMagnetic n γ (cartanFrame r) k,translatedMagnetic n γ 1 i⟫_ℂ‖^2:=by
    rw [←screen_minimal_transport n γ i]
    change ‖⟪planeToCompact n p (translatedMagnetic n γ 1 i),
      planeToCompact n p (translatedMagnetic n γ (cartanFrame r) k)⟫_ℂ‖^2=_
    rw [(planeToCompact n p).inner_map_map,norm_inner_symm]
  simp only [hread,Nat.cast_add,Nat.cast_one]
  rw [←Finset.sum_div,←Finset.mul_sum]
  unfold screenEnergy c
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun k:MagIx n=>fun i:MagIx n=>
    ‖⟪translatedMagnetic n γ (cartanFrame r) k,translatedMagnetic n γ 1 i⟫_ℂ‖^2)]

theorem screenForm_projection_bound (n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    screenForm n γ a (screenP n γ v)≤greenMinimalScalar γ n*screenEnergy n γ 1 v := by
  let P:=screenP n γ v
  let F:Frame→ℝ≥0∞:=fun G=>ENNReal.ofReal (screenWeight a G*screenEnergy n γ G P)
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp ((screenWeight_measurable a).mul (screenEnergy_meas n γ P))
  have hRight:∀G:Frame,∀u:SU2,F (G*SL2C.ofSU2 u)=F G:=by
    intro G u
    unfold F
    rw [screenWeight_right,actual_screenEnergy_rightK]
  have hPolar:ENNReal.ofReal (screenForm n γ a P)=
      ∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR r):=by
    rw [screenForm_lintegral n γ a ha P]
    change (∫⁻G:Frame,F G ∂screenHaar)=_
    unfold screenHaar
    rw [lintegral_smul_measure,actual_green_polar_lintegral F hF hRight,
      smul_eq_mul,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  have hAng(r:ℝ)(hr:0<r): angularL F (diagR r)=
      ENNReal.ofReal (screenY a r*(screenEnergy n γ 1 v*
        (∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i))/((n:ℝ)+1))) := by
    unfold angularL
    have e(u:SU2):F (SL2C.ofSU2 u*diagR r)=
        ENNReal.ofReal (screenY a r*screenEnergy n γ (embed u*cartanFrame r) P):=by
      unfold F
      rw [screenWeight_left,screenWeight_diagR a r hr.le,cartan_bridge]
    simp_rw [e]
    have hi:Integrable (fun u:SU2=>screenEnergy n γ (embed u*cartanFrame r) P) H:=by
      apply Integrable.mono' (integrable_const (‖P‖^2))
      · exact ((screenEnergy_meas n γ P).comp
          (SL2C.continuous_ofSU2.measurable.mul measurable_const)).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro u
        rw [Real.norm_of_nonneg (screenEnergy_nonneg n γ _ P)]
        exact screenEnergy_bound n γ _ P
    rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Filter.Eventually.of_forall
      (fun u=>mul_nonneg (screenY_nonneg a r hr.le) (screenEnergy_nonneg n γ _ P))),
      integral_const_mul,screened_projection_angular]
  have hrad(r:ℝ)(hr:0<r):ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR r)≤
      ENNReal.ofReal ((screenEnergy n γ 1 v/((n:ℝ)+1))*greenNumerator γ n r):=by
    rw [hAng r hr,←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsum : 0≤∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i):=
      sum_nonneg fun i _=>screenEnergy_nonneg n γ _ _
    have e : Real.exp (-r)*Real.sinh r*(∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i))=greenNumerator γ n r:=by
      rw [←minimalGreenTrace_eq]
      unfold minimalGreenTrace screenEnergy
      simp_rw [actualMagneticProjector_energy]
    rw [←e]
    have hs := (sinh_pos_iff.mpr hr)
    have hexp:Real.exp (-a*r)≤Real.exp (-r):=exp_le_exp.mpr (by nlinarith)
    have hfac:0≤screenEnergy n γ 1 v*((Real.sinh r)*(∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i)))/((n:ℝ)+1):=div_nonneg (mul_nonneg (screenEnergy_nonneg n γ _ _) (mul_nonneg hs.le hsum)) (by positivity)
    unfold screenY
    calc
      _=Real.exp (-a*r)*(screenEnergy n γ 1 v*((Real.sinh r)*(∑ i:MagIx n,screenEnergy n γ (cartanFrame r) (translatedMagnetic n γ 1 i)))/((n:ℝ)+1)):=by field_simp [hs.ne'] <;> ring
      _≤Real.exp (-r)*_:=mul_le_mul_of_nonneg_right hexp hfac
      _=_:=by ring
  have hi:IntegrableOn (fun r=>(screenEnergy n γ 1 v/((n:ℝ)+1))*greenNumerator γ n r) (Ioi 0):=
    (actual_green_all_ranks γ n).1.const_mul _
  have hn : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      0≤(screenEnergy n γ 1 v/((n:ℝ)+1))*greenNumerator γ n r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (div_nonneg (screenEnergy_nonneg n γ _ _) (by positivity)) (green_nonneg γ n hr)
  have hb:ENNReal.ofReal (screenForm n γ a P)≤ENNReal.ofReal (greenMinimalScalar γ n*screenEnergy n γ 1 v):=by
    rw [hPolar]
    calc
      _≤∫⁻r in Ioi (0:ℝ),ENNReal.ofReal ((screenEnergy n γ 1 v/((n:ℝ)+1))*greenNumerator γ n r):=
        lintegral_mono_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact hrad r hr)
      _=_:=by rw [←ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul]; unfold greenMinimalScalar; congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (div_nonneg (integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact green_nonneg γ n hr)) (by positivity))
    (screenEnergy_nonneg n γ _ _))).mp hb

#print axioms screened_projection_angular
#print axioms screenForm_projection_bound
end
end LQG.SpinFoam.Magnetic
