import LQG.Kinematics.ALRealContinuousCylinderTests
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
/-! Construct the true regular Borel probability without assuming that
an uncountable coordinate map is measurable for the full product
Borel sigma algebra. It is enough that its continuous real tests are
measurable. Riesz–Markov builds law on that larger sigma algebra. -/
noncomputable section
open Set Filter MeasureTheory CompactlySupportedContinuousMap
open scoped ENNReal Topology CompactlySupported
namespace LQG.Kinematics.RadIndex
variable {Ω X:Type*}[MeasurableSpace Ω][TopologicalSpace X][T2Space X][CompactSpace X]
 [MeasurableSpace X][BorelSpace X]
variable (ν:Measure Ω)[IsProbabilityMeasure ν](s:Ω→X)
 (test:∀f:C(X,ℝ),Measurable (fun ω=>f (s ω)))
theorem observed_integrable (f:C_c(X,ℝ)):Integrable (fun ω=>f (s ω)) ν:=by
 refine (integrable_const (‖f.toContinuousMap‖:ℝ)).mono'
   (test f.toContinuousMap).aestronglyMeasurable ?_
 exact Filter.Eventually.of_forall (fun ω=>f.toContinuousMap.norm_coe_le_norm (s ω))
def observable_integral:C_c(X,ℝ) →ₚ[ℝ] ℝ:=PositiveLinearMap.mk₀
 {toFun:=fun f=>∫ω,f (s ω) ∂ν
  map_add':=fun f g=>integral_add (observed_integrable ν s test f) (observed_integrable ν s test g)
  map_smul':=fun c f=>integral_smul c (fun ω=>f (s ω))}
 (fun f hf=>integral_nonneg (fun ω=>hf (s ω)))
def radon:Measure X:=RealRMK.rieszMeasure (observable_integral ν s test)
instance radon_regular:(radon ν s test).Regular:=by unfold radon;infer_instance
instance radon_finite:IsFiniteMeasure (radon ν s test):=by unfold radon;infer_instance
theorem moments (f:C_c(X,ℝ)):∫x,f x ∂radon ν s test=∫ω,f (s ω) ∂ν:=
 RealRMK.integral_rieszMeasure (observable_integral ν s test) f
theorem continuous_moments (f:C(X,ℝ)):∫x,f x ∂radon ν s test=∫ω,f (s ω) ∂ν:=
 moments ν s test (CompactlySupportedContinuousMap.continuousMapEquiv f)
instance radon_probability:IsProbabilityMeasure (radon ν s test):=by
 constructor
 have h:=continuous_moments ν s test (1:C(X,ℝ))
 have real:((radon ν s test) Set.univ).toReal=1:=by
   simpa [measureReal_def] using h
 have id:=ENNReal.ofReal_toReal (measure_ne_top (radon ν s test) Set.univ)
 rwa [real,ENNReal.ofReal_one,eq_comm] at id
theorem regular_unique (μ:Measure X)[μ.Regular]
 (matched:∀f:C(X,ℝ),∫x,f x ∂μ=∫ω,f (s ω) ∂ν):μ=radon ν s test:=by
 apply Measure.ext_of_integral_eq_on_compactlySupported
 exact fun f=>(matched f.toContinuousMap).trans (moments ν s test f).symm
end LQG.Kinematics.RadIndex
