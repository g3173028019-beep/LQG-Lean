import LQG.SpinFoam.RepairCompactCarrierChart
import LQG.SpinFoam.CompactPolarMoment
import LQG.SpinFoam.BoostMeasure
import LQG.SpinFoam.PortLowestBeta
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The real radial laws in the actual compact Hopf chart and the
normalized weighted affine plane. Both are derived from the true
compact Schur moments and the exact original radial Beta integral,
not assumed as a chart disintegration. -/
noncomputable section
namespace LQG.SpinFoam.CompactChartMeasure
open MeasureTheory Complex Matrix Set
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open scoped ENNReal Polynomial
set_option maxHeartbeats 250000

def uniform01 : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsFiniteMeasure uniform01 := by unfold uniform01; infer_instance

/-- The old exact Hausdorff-moment argument on the genuine compact
interval. It is applied below to both the actual Haar radial
coordinate and the original weighted plane coordinate. -/
theorem radial_moment_law {X:Type*} [MeasurableSpace X] (μ:Measure X)
    [IsProbabilityMeasure μ] (r:X→ℝ) (hm:Measurable r)
    (hr:∀ x,r x∈Icc 0 1)
    (hp:∀ n:ℕ,(∫ x,(r x)^n ∂μ)=1/((n:ℝ)+1)) :
    μ.map r=uniform01 := by
  have hnint (n:ℕ):Integrable (fun x=>(r x)^n) μ :=
    Integrable.of_bound (hm.pow_const n).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (pow_nonneg (hr x).1 _)]
      exact pow_le_one₀ (hr x).1 (hr x).2)
  have hpoly (p:Polynomial ℝ): Integrable (fun x=>p.eval (r x)) μ ∧
      (∫ x,p.eval (r x) ∂μ)=(∫ t in (0:ℝ)..1,p.eval t) := by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      simp only [Polynomial.eval_add]
      exact ⟨a.1.add b.1,by rw [integral_add a.1 b.1,
        intervalIntegral.integral_add (p.continuous.intervalIntegrable 0 1) (q.continuous.intervalIntegrable 0 1),a.2,b.2]⟩
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      refine ⟨(hnint n).const_mul a,?_⟩
      rw [integral_const_mul,intervalIntegral.integral_const_mul,hp,integral_pow]
      simp
  haveI : IsProbabilityMeasure (μ.map r) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  rw [uniform01,←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)]
  let a:=∫ x,f (r x) ∂μ
  let b:=∫ t in (0:ℝ)..1,f t
  change a=b
  by_contra neq
  let ε:=|a-b|/4
  have pos:0<ε:=div_pos (abs_pos.mpr (sub_ne_zero.mpr neq)) (by norm_num)
  obtain ⟨p,near⟩:=exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn ε pos
  let u:=∫ x,p.eval (r x) ∂μ
  let v:=∫ t in (0:ℝ)..1,p.eval t
  have huv:u=v:=(hpoly p).2
  have hf : Integrable (fun x=>f (r x)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hm).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x=>f.norm_coe_le_norm (r x))
  have ha:|u-a|≤ε:=by
    have h:=norm_integral_le_of_norm_le_const (μ:=μ) (C:=ε) (f:=fun x=>p.eval (r x)-f (r x))
      (Filter.Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using (near _ (hr x)).le)
    simpa only [integral_sub (hpoly p).1 hf,Measure.real_def,measure_univ,ENNReal.toReal_one,mul_one,Real.norm_eq_abs] using h
  have hb:|v-b|≤ε:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun t=>p.eval t-f t) (fun t ht=>by
        rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at ht
        simpa only [Real.norm_eq_abs] using (near t ⟨ht.1.le,ht.2⟩).le)
    simpa only [intervalIntegral.integral_sub (p.continuous.intervalIntegrable 0 1) (f.continuous.intervalIntegrable 0 1),
      Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h
  have htriangle:|a-b|≤|u-a|+|v-b|:=by
    rw [←huv]
    calc
      _=|(a-u)+(u-b)|:=by rw [sub_add_sub_cancel]
      _≤|a-u|+|u-b|:=abs_add_le _ _
      _=_:=by rw [abs_sub_comm a u]
  dsimp [ε] at ha hb
  linarith only [ha,hb,htriangle,abs_pos.mpr (sub_ne_zero.mpr neq)]

def hopfSecond (g:SU2) : ℝ := normSq (g.val 1 0)
theorem hopfSecond_range (g:SU2) : hopfSecond g∈Icc 0 1 := by
  have h:=ray_unit g
  change normSq (g.val 0 0)+hopfSecond g=1 at h
  exact ⟨normSq_nonneg _,by linarith [normSq_nonneg (g.val 0 0)]⟩
theorem hopfSecond_cont : Continuous hopfSecond := continuous_normSq.comp (continuous_subtypeVal.matrix_elem 1 0)
theorem hopfSecond_uniform : H.map hopfSecond=uniform01 := by
  apply radial_moment_law H hopfSecond hopfSecond_cont.measurable hopfSecond_range
  intro n
  have hh:=polar_even_moment n (z:=(0,1)) (by simp [sizeSq])
  have eq (g:SU2):hopfSecond g^n=polarMoment (2*n) (0,1) g:=by
    simp [hopfSecond,polarMoment,herm,ray,normSq_eq_norm_sq,pow_mul]
  simp_rw [eq]
  exact hh

theorem chart_pole_null : ∀ᵐ g:SU2 ∂H,g.val 0 0≠0 := by
  have hmass:H (hopfSecond⁻¹' ({1}:Set ℝ))=0 := by
    rw [←Measure.map_apply hopfSecond_cont.measurable (measurableSet_singleton _),hopfSecond_uniform]
    simp [uniform01]
  rw [ae_iff]
  apply measure_mono_null _ hmass
  intro g hg
  have hz : g.val 0 0=0 := Classical.not_not.mp hg
  have hu:=ray_unit g
  change normSq (g.val 0 0)+hopfSecond g=1 at hu
  rw [hz,normSq_zero,zero_add] at hu
  exact hu

def coord (g:SU2) : ℂ := g.val 1 0/g.val 0 0
theorem coord_measurable : Measurable coord := by
  unfold coord
  exact ((continuous_subtypeVal.matrix_elem (1:Fin 2) 0).measurable).div
    ((continuous_subtypeVal.matrix_elem (0:Fin 2) 0).measurable)

def chartMeasure : Measure ℂ := H.map coord
instance : IsProbabilityMeasure chartMeasure := (Measure.isProbabilityMeasure_map_iff coord_measurable.aemeasurable).mpr inferInstance

def planeRad (z:ℂ) : ℝ := ‖z‖^2/(1+‖z‖^2)
theorem planeRad_cont : Continuous planeRad := by
  unfold planeRad
  have h : Continuous (fun z:ℂ=>‖z‖^2) := continuous_norm.pow 2
  exact h.div₀ (continuous_const.add h) (fun z=>by positivity)
theorem planeRad_range (z:ℂ) : planeRad z∈Icc 0 1 := by
  unfold planeRad
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem actual_chart_radial (g:SU2) (hg:g.val 0 0≠0) : planeRad (coord g)=hopfSecond g := by
  have hu:=ray_unit g
  change normSq (g.val 0 0)+normSq (g.val 1 0)=1 at hu
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hu
  have hp:0<‖g.val 0 0‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
  unfold planeRad coord hopfSecond
  rw [norm_div,div_pow,normSq_eq_norm_sq]
  calc
    _=‖g.val 1 0‖^2/(‖g.val 0 0‖^2+‖g.val 1 0‖^2) := by field_simp [hp.ne']
    _=_ := by rw [hu,div_one]

theorem chartMeasure_radial : chartMeasure.map planeRad=uniform01 := by
  unfold chartMeasure
  rw [Measure.map_map planeRad_cont.measurable coord_measurable]
  change Measure.map (fun g:SU2=>planeRad (coord g)) H=uniform01
  rw [Measure.map_congr (Filter.Eventually.mono chart_pole_null (fun g hg=>actual_chart_radial g hg))]
  exact hopfSecond_uniform

def densityReal (z:ℂ) : ℝ := (Real.pi*(1+‖z‖^2)^2)⁻¹
def density (z:ℂ) : ℝ≥0∞ := ENNReal.ofReal (densityReal z)
theorem densityReal_pos (z:ℂ) : 0<densityReal z := by unfold densityReal;positivity
theorem density_measurable : Measurable density := by unfold density densityReal;fun_prop
def planeMeasure : Measure ℂ := (volume:Measure ℂ).withDensity density

theorem real_radial_integral (n:ℕ) :
    (∫ z:ℂ,densityReal z*(planeRad z)^n)=1/((n:ℝ)+1) := by
  have he (z:ℂ):densityReal z*(planeRad z)^n=
    Real.pi⁻¹ * ((‖z‖^2)^n/(1+‖z‖^2)^(n+2)) := by
    unfold densityReal planeRad
    rw [div_pow,pow_add]
    field_simp [Real.pi_ne_zero,show 1+‖z‖^2≠0 by positivity]
  simp_rw [he]
  rw [integral_const_mul,complex_normSq_radial (fun t:ℝ=>t^n/(1+t)^(n+2)),(radial_integral n).2]
  field_simp [Real.pi_ne_zero]

theorem densityReal_integrable : Integrable densityReal volume := by
  by_contra h
  have hh:=real_radial_integral 0
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_add,div_one] at hh
  rw [integral_undef h] at hh
  norm_num at hh
instance : IsProbabilityMeasure planeMeasure := by
  constructor
  unfold planeMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold density
  rw [←ofReal_integral_eq_lintegral_ofReal densityReal_integrable
    (Filter.Eventually.of_forall fun z=>(densityReal_pos z).le)]
  have hh:=real_radial_integral 0
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_add,div_one] at hh
  rw [hh,ENNReal.ofReal_one]

theorem planeMeasure_radial : planeMeasure.map planeRad=uniform01 := by
  apply radial_moment_law planeMeasure planeRad planeRad_cont.measurable planeRad_range
  intro n
  unfold planeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul density_measurable
    (Filter.Eventually.of_forall fun z=>ENNReal.ofReal_lt_top) (fun z=>planeRad z^n)]
  simp only [density,ENNReal.toReal_ofReal (densityReal_pos _).le,smul_eq_mul]
  exact real_radial_integral n

#print axioms hopfSecond_uniform
#print axioms chartMeasure_radial
#print axioms planeMeasure_radial
end LQG.SpinFoam.CompactChartMeasure
