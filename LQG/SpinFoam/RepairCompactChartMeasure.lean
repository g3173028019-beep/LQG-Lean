import LQG.SpinFoam.RepairCompactChartRadialLaw
import LQG.Kinematics.FluxCartan
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact projective Haar-to-affine-plane disintegration of the actual
normalized compact carrier. Both probability laws have the same
proved radial law, and the true torus rotations remove their angle.
There is no assumed projective measure or numerical quadrature. -/
noncomputable section
namespace LQG.SpinFoam.CompactChartMeasure
open MeasureTheory MeasureTheory.Measure TopologicalSpace Complex Matrix Set
open LQG.Kinematics.Graph
open scoped ENNReal BoundedContinuousFunction
set_option maxHeartbeats 300000

def rot (w:Circle) (z:ℂ) : ℂ := (w:ℂ)*z
theorem rot_measurable (w:Circle) : Measurable (rot w) := by unfold rot;fun_prop

theorem coord_left_torus (u:Circle) (g:SU2) :
    coord (Flux.torus u*g)=((u:ℂ)⁻¹/(u:ℂ))*coord g := by
  unfold coord
  change ((Flux.torus u).val*g.val) 1 0/((Flux.torus u).val*g.val) 0 0=_
  simp only [Flux.torus,Matrix.diagonal_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Circle.coe_inv]
  exact mul_div_mul_comm _ _ _ _

theorem exists_left_torus_rotation (w:Circle) :
    ∃ u:Circle, ((u:ℂ)⁻¹/(u:ℂ))=(w:ℂ) := by
  let t:ℝ := -(Complex.arg (w:ℂ))/2
  refine ⟨Circle.exp t,?_⟩
  rw [Circle.coe_exp,div_eq_mul_inv,←Complex.exp_neg,←Complex.exp_add]
  have harg : Complex.exp ((Complex.arg (w:ℂ):ℂ)*Complex.I)=(w:ℂ) := by
    have hh:=Complex.norm_mul_exp_arg_mul_I (w:ℂ)
    rwa [Circle.norm_coe,ofReal_one,one_mul] at hh
  rw [←harg]
  congr 1
  unfold t
  push_cast
  ring

theorem chart_rot_preserving (w:Circle) : MeasurePreserving (rot w) chartMeasure chartMeasure := by
  obtain ⟨u,hu⟩:=exists_left_torus_rotation w
  refine ⟨rot_measurable w,?_⟩
  unfold chartMeasure
  rw [Measure.map_map (rot_measurable w) coord_measurable]
  have he : rot w ∘ coord=coord ∘ (fun g:SU2=>Flux.torus u*g) := by
    funext g
    change (w:ℂ)*coord g=coord (Flux.torus u*g)
    rw [coord_left_torus,hu]
  rw [he,←Measure.map_map coord_measurable (measurePreserving_mul_left H (Flux.torus u)).measurable,
    (measurePreserving_mul_left H (Flux.torus u)).map_eq]

def rotIso (w:Circle) : ℂ≃ₗᵢ[ℝ]ℂ where
  toLinearEquiv := {
    toFun := rot w
    invFun := rot w⁻¹
    left_inv := by intro z;unfold rot;rw [Circle.coe_inv,←mul_assoc,inv_mul_cancel₀
      (by exact Circle.coe_ne_zero w),one_mul]
    right_inv := by intro z;unfold rot;rw [Circle.coe_inv,←mul_assoc,mul_inv_cancel₀
      (by exact Circle.coe_ne_zero w),one_mul]
    map_add' := by intro x y;unfold rot;ring
    map_smul' := by intro r z;unfold rot; simp only [Complex.real_smul,RingHom.id_apply];ring }
  norm_map' := by intro z;change ‖(w:ℂ)*z‖=‖z‖;rw [norm_mul,Circle.norm_coe,one_mul]

theorem density_rot (w:Circle) (z:ℂ) : densityReal (rot w z)=densityReal z := by
  unfold densityReal rot
  rw [norm_mul,Circle.norm_coe,one_mul]

theorem plane_rot_integral (w:Circle) (f:ℂ→ᵇℝ) :
    (∫ z,f (rot w z) ∂planeMeasure)=∫ z,f z ∂planeMeasure := by
  unfold planeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul density_measurable
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) (fun z=>f (rot w z)),
    integral_withDensity_eq_integral_toReal_smul density_measurable
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) f]
  simp only [density,ENNReal.toReal_ofReal (densityReal_pos _).le,smul_eq_mul]
  have hmeas : Measurable (fun z=>densityReal z*f z) := by unfold densityReal;fun_prop
  calc
    _=∫ z,(fun t=>densityReal t*f t) (rot w z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z=>by
        change densityReal z*f (rot w z)=densityReal (rot w z)*f (rot w z)
        rw [density_rot]
    _=_ := by
      rw [←integral_map (rot_measurable w).aemeasurable hmeas.aestronglyMeasurable]
      change ∫ z,densityReal z*f z ∂((volume:Measure ℂ).map (rotIso w))=_
      rw [(rotIso w).measurePreserving.map_eq]

theorem chart_rot_integral (w:Circle) (f:ℂ→ᵇℝ) :
    (∫ z,f (rot w z) ∂chartMeasure)=∫ z,f z ∂chartMeasure := by
  rw [←integral_map (rot_measurable w).aemeasurable f.continuous.aestronglyMeasurable,
    (chart_rot_preserving w).map_eq]

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
abbrev angleMeasure : Measure Circle := haarMeasure (⊤:PositiveCompacts Circle)
local instance : IsProbabilityMeasure angleMeasure where measure_univ:=haarMeasure_self

def angularMean (f:ℂ→ᵇℝ) (z:ℂ) : ℝ := ∫ w:Circle,f (rot w z) ∂angleMeasure

theorem angularMean_measurable (f:ℂ→ᵇℝ) : Measurable (angularMean f) := by
  have hcont : Continuous (Function.uncurry (fun z:ℂ=>fun w:Circle=>f (rot w z))) := by
    unfold Function.uncurry rot;fun_prop
  exact hcont.stronglyMeasurable.integral_prod_right.measurable

theorem angularMean_radial (f:ℂ→ᵇℝ) (z:ℂ) :
    angularMean f z=angularMean f (‖z‖:ℂ) := by
  let u:=Circle.exp (Complex.arg z)
  have hz : (u:ℂ)*(‖z‖:ℂ)=z := by
    change (Circle.exp (Complex.arg z):ℂ)*(‖z‖:ℂ)=z
    rw [mul_comm,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
  unfold angularMean
  calc
    _=∫ w:Circle,f (rot (u*w) (‖z‖:ℂ)) ∂angleMeasure := by
      apply integral_congr_ae
      filter_upwards with w
      unfold rot
      calc
        _=f ((w:ℂ)*((u:ℂ)*(‖z‖:ℂ))) := congrArg f (congrArg (fun t:ℂ=>(w:ℂ)*t) hz.symm)
        _=_ := by rw [Circle.coe_mul];congr 1;ring
    _=_ := integral_mul_left_eq_self (μ:=angleMeasure) (fun w:Circle=>f (rot w (‖z‖:ℂ))) u

theorem angularMean_integral (ν:Measure ℂ) [IsProbabilityMeasure ν] (f:ℂ→ᵇℝ)
    (hrot:∀ w:Circle,(∫ z,f (rot w z) ∂ν)=∫ z,f z ∂ν) :
    (∫ z,angularMean f z ∂ν)=∫ z,f z ∂ν := by
  have hcont : Continuous (Function.uncurry (fun z:ℂ=>fun w:Circle=>f (rot w z))) := by
    unfold Function.uncurry rot;fun_prop
  have hints : Integrable (Function.uncurry (fun z:ℂ=>fun w:Circle=>f (rot w z))) (ν.prod angleMeasure) :=
    Integrable.of_bound hcont.aestronglyMeasurable ‖f‖ (Filter.Eventually.of_forall fun z=>f.norm_coe_le_norm _)
  unfold angularMean
  rw [integral_integral_swap hints]
  simp_rw [hrot]
  simp [Measure.real_def]

def radialInverse (t:ℝ) : ℂ := (Real.sqrt (t/(1-t)):ℝ)
theorem radialInverse_measurable : Measurable radialInverse := by unfold radialInverse;fun_prop
theorem radialInverse_exact (z:ℂ) : radialInverse (planeRad z)=(‖z‖:ℂ) := by
  unfold radialInverse planeRad
  have hn : 1+‖z‖^2≠0 := by positivity
  have he : (‖z‖^2/(1+‖z‖^2))/(1-‖z‖^2/(1+‖z‖^2))=‖z‖^2 := by
    have hh : 1-‖z‖^2/(1+‖z‖^2)=(1+‖z‖^2)⁻¹ := by field_simp;ring
    rw [hh];field_simp
  rw [he,Real.sqrt_sq (norm_nonneg _)]

theorem angularMean_radial_integral (ν:Measure ℂ) (f:ℂ→ᵇℝ) :
    (∫ z,angularMean f z ∂ν)=∫ t,angularMean f (radialInverse t) ∂(ν.map planeRad) := by
  change _=∫ t,(angularMean f∘radialInverse) t ∂(ν.map planeRad)
  rw [integral_map planeRad_cont.aemeasurable ((angularMean_measurable f).comp radialInverse_measurable).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  change angularMean f z=angularMean f (radialInverse (planeRad z))
  rw [radialInverse_exact]
  exact angularMean_radial f z

/-- Exact normalized compact projective Haar disintegration in the
same affine plane used by the principal-series physical carrier. -/
theorem actual_projective_haar_plane : chartMeasure=planeMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  calc
    _=∫ z,angularMean f z ∂chartMeasure := (angularMean_integral _ f (fun w=>chart_rot_integral w f)).symm
    _=∫ t,angularMean f (radialInverse t) ∂(chartMeasure.map planeRad) :=
      angularMean_radial_integral _ f
    _=∫ t,angularMean f (radialInverse t) ∂(planeMeasure.map planeRad) := by rw [chartMeasure_radial,planeMeasure_radial]
    _=∫ z,angularMean f z ∂planeMeasure := (angularMean_radial_integral _ f).symm
    _=_ := angularMean_integral _ f (fun w=>plane_rot_integral w f)

theorem actual_chart_measurePreserving : MeasurePreserving coord H planeMeasure :=
  ⟨coord_measurable,actual_projective_haar_plane⟩

#print axioms actual_projective_haar_plane
#print axioms actual_chart_measurePreserving
end LQG.SpinFoam.CompactChartMeasure
