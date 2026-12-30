import LQG.Kinematics.JointFluxLinear
import LQG.Kinematics.FluxBornMeasure
/-! Born probabilities of whole, finitely supported charge configurations.
These are norms of genuine joint Hilbert-space projections. Every
normalizable state samples only countably many configurations, although
there are uncountably many possibilities in the full AL representation. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open MeasureTheory SpinAxis Spatial
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)
def mass (v:GlobalH) (q:Physical n):ℝ≥0∞:=(↑(‖(jointGrade n d q).orthogonalProjectionOnto v‖₊^2):ℝ≥0∞)
def density (v:GlobalH) (i:Ind n d):ℝ≥0∞:=(↑(‖inner ℂ (basis n d i) v‖₊^2):ℝ≥0∞)
theorem density_sum (v:GlobalH):∑'i:Ind n d,density n d v i=(↑(‖v‖₊^2):ℝ≥0∞):=by
  unfold density;rw [←ENNReal.coe_tsum ((basis n d).summable_nnNorm_inner_sq v),(basis n d).tsum_nnNorm_inner_sq]
theorem density_fibre (v:GlobalH) (q:Physical n):
    (∑'k:Assembly.fibre (jointGrade n d) q,density n d v ⟨q,k⟩)=mass n d v q := by
  let B:=Assembly.localBasis (jointGrade n d) q
  let P:=(jointGrade n d q).orthogonalProjectionOnto v
  have e(k:Assembly.fibre (jointGrade n d) q):
      density n d v ⟨q,k⟩=(↑(‖inner ℂ (B k) P‖₊^2):ℝ≥0∞):=by
    unfold density basis;rw [Assembly.basis_apply]
    change (↑(‖inner ℂ ((B k).val) v‖₊^2):ℝ≥0∞)=_
    rw [←(jointGrade n d q).inner_orthogonalProjectionOnto_eq_of_mem_left (B k) v]
  simp_rw [e];rw [←ENNReal.coe_tsum (B.summable_nnNorm_inner_sq P),B.tsum_nnNorm_inner_sq];rfl
theorem mass_total (v:GlobalH):∑'q,mass n d v q=(↑(‖v‖₊^2):ℝ≥0∞):=by
  simp_rw [←density_fibre n d v]
  rw [←tsum_sigma'];exact density_sum n d v
theorem countable_charges (v:GlobalH):(Function.support (mass n d v)).Countable :=
  Summable.countable_support_ennreal (by rw [mass_total];exact ENNReal.coe_ne_top)

def law (a:Point→ℝ) (v:GlobalH):Measure ℝ:=Measure.sum (fun q:Physical n=>mass n d v q • Measure.dirac (readout q.val a))
instance finite_law (a:Point→ℝ) (v:GlobalH):IsFiniteMeasure (law n d a v):=by
  constructor;rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one,mass_total,ENNReal.coe_lt_top]
theorem measure_as_modes (a:Point→ℝ) (v:GlobalH):
    law n d a v=Measure.sum (fun i:Ind n d=>density n d v i • Measure.dirac (Rate n d a i)):=by
  ext s hs;rw [law,Measure.sum_apply _ hs,Measure.sum_apply _ hs,tsum_sigma']
  apply tsum_congr;intro q
  simp only [smul_apply,smul_eq_mul,Rate,ENNReal.tsum_mul_right,density_fibre]
theorem born_is_joint_pushforward (a:Point→ℝ) (v:GlobalH):
    Born.measure n d a v=law n d a v := by
  apply Measure.ext_of_charFun;funext t;rw [Born.born_character]
  let f(r:ℝ):=Flux.oscillator r t
  have co:Continuous f:=by unfold f Flux.oscillator;fun_prop
  have integ:Integrable f (law n d a v):=Integrable.of_bound co.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun r=>le_of_eq (Spin.PW.oscillator_norm r t))
  have e:charFun (law n d a v) t=∫r,f r ∂law n d a v:=by
    rw [charFun_apply_real];congr 1;funext r;unfold f Flux.oscillator;congr 1;ring
  rw [e,measure_as_modes];rw [measure_as_modes] at integ
  rw [integral_sum_measure integ,←(basis n d).tsum_inner_mul_inner v (weighted n d a t v)]
  apply tsum_congr;intro i
  have ei:=Spectrum.eigen_coeff n d a (Rate n d a i) ⟨basis n d i,simultaneous n d i a⟩ t v
  rw [integral_smul_measure,integral_dirac];change _=(density n d v i).toReal • f (Rate n d a i)
  change inner ℂ (basis n d i) (weighted n d a t v)=_ at ei
  rw [ei];let z:=inner ℂ (basis n d i) v
  have len:(↑(‖z‖^2):ℂ)=z*star z:=by rw [←Complex.normSq_eq_norm_sq,Complex.star_def,Complex.mul_conj]
  change inner ℂ v (basis n d i)*(f (Rate n d a i)*z)=((↑(‖z‖₊^2):ℝ≥0∞).toReal) • f (Rate n d a i)
  simp only [ENNReal.coe_toReal,NNReal.coe_pow,coe_nnNorm,Complex.real_smul]
  rw [len,←inner_conj_symm v (basis n d i)];change star z*(f _*z)=(z*star z)*f _;ring
#print axioms countable_charges
#print axioms born_is_joint_pushforward
end LQG.Kinematics.Graph.PL.Surface.Joint
