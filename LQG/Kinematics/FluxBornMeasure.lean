import LQG.Kinematics.AtomicFluxDictionary
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
/-! Scalar Born measure of the actual unbounded spatial generator,
including arbitrary non-cylindrical vectors in nonseparable AL space.
Its Fourier transform is the genuine surface Weyl matrix coefficient. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Born
open MeasureTheory SpinAxis Spatial Spectrum
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction) (a:Point→ℝ)
def measure (v:GlobalH) : Measure ℝ :=
  Measure.sum (fun i:Index n d a=>(↑(‖inner ℂ (basis n d a i) v‖₊^2):ℝ≥0∞) • Measure.dirac i.1)
theorem mass (v:GlobalH) : measure n d a v Set.univ=(↑(‖v‖₊^2):ℝ≥0∞) := by
  rw [measure,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.coe_tsum ((basis n d a).summable_nnNorm_inner_sq v),(basis n d a).tsum_nnNorm_inner_sq]
instance finite (v:GlobalH) : IsFiniteMeasure (measure n d a v):=⟨by rw [mass];exact ENNReal.coe_lt_top⟩
theorem born_character (v:GlobalH) (t:ℝ) :
    charFun (measure n d a v) t=inner ℂ v (weighted n d a t v) := by
  let f(r:ℝ):=Flux.oscillator r t
  have co:Continuous f:=by unfold f Flux.oscillator;fun_prop
  have integ:Integrable f (measure n d a v):=Integrable.of_bound co.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun r=>le_of_eq (Spin.PW.oscillator_norm r t))
  have e:charFun (measure n d a v) t=∫r,f r ∂measure n d a v:=by
    rw [charFun_apply_real];congr 1;funext r;unfold f Flux.oscillator;congr 1;ring
  rw [e,measure,integral_sum_measure integ,←(basis n d a).tsum_inner_mul_inner v (weighted n d a t v)]
  apply tsum_congr;intro i
  rw [integral_smul_measure,integral_dirac,coefficients n d a]
  let z:=inner ℂ (basis n d a i) v
  have len:(↑(‖z‖^2):ℂ)=z*star z:=by rw [←Complex.normSq_eq_norm_sq,Complex.star_def,Complex.mul_conj]
  change ((↑(‖z‖₊^2):ℝ≥0∞).toReal) • f i.1=inner ℂ v (basis n d a i)*(f i.1*z)
  simp only [ENNReal.coe_toReal,NNReal.coe_pow,coe_nnNorm,Complex.real_smul]
  rw [len,←inner_conj_symm v (basis n d a i)];change (z*star z)*f i.1=star z*(f i.1*z);ring
#print axioms mass
#print axioms born_character
end LQG.Kinematics.Graph.PL.Surface.Born
