import LQG.Phenomenology.SolvableLQCVolume
import LQG.Phenomenology.PositiveFrequencyObstruction
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # A strip of analyticity actually supplied by both chiral volume moments
A nonzero chiral wave profile in the formal cosh calculation is not
automatically a physical positive-frequency state. For continuous profile
derivatives the *actual* pair of integrability hypotheses in VolumeDomain,
not an assumption of analytic continuation, yields an analytic Fourier
representative on the whole real momentum axis.
-/
namespace LQG.Phenomenology.SpectralDomain

open LQG.Phenomenology.SolvableLQC MeasureTheory Set Filter Topology
noncomputable section

private theorem integrable_abs_decay {b : ℝ} (hb : 0<b) :
    Integrable (fun x : ℝ=>Real.exp (-b*|x|)) := by
  have h := exp_neg_integrableOn_Ioi 0 hb
  have hr : IntegrableOn (fun x : ℝ=>Real.exp (-b*|x|)) (Ioi 0) :=
    (integrableOn_congr_fun (f:=fun x : ℝ=>Real.exp (-b*x)) (by intro x hx;dsimp only;rw [abs_of_pos (show 0<x from hx)]) measurableSet_Ioi).1 h
  have hp : IntegrableOn (fun x : ℝ=>Real.exp (-b * -x)) (Iio 0) := by
    apply IntegrableOn.comp_neg_Iio (c:=(0:ℝ)) (f:=fun x : ℝ=>Real.exp (-b*x))
    simpa only [neg_zero] using h
  have hl : IntegrableOn (fun x : ℝ=>Real.exp (-b*|x|)) (Iio 0) :=
    (integrableOn_congr_fun (f:=fun x : ℝ=>Real.exp (-b * -x)) (by intro x hx;dsimp only;rw [abs_of_neg (show x<0 from hx)]) measurableSet_Iio).1 hp
  have hR : IntegrableOn (fun x : ℝ=>Real.exp (-b*|x|)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hr
  simpa [Iio_union_Ici] using hl.union hR

private theorem exponential_young (v : ℝ) {r : ℝ} (hr : 0≤r) (k x : ℝ) :
    2*r*Real.exp (v*|x|) ≤
    r^2*Real.exp (k*|x|)+Real.exp (-(k-2*v)*|x|) := by
  let a:=r*Real.exp ((k/2)*|x|)
  let b:=Real.exp ((v-k/2)*|x|)
  have h1 : a^2=r^2*Real.exp (k*|x|) := by
    unfold a;rw [mul_pow,←Real.exp_natCast_mul];congr 2;push_cast;ring
  have h2 : b^2=Real.exp (-(k-2*v)*|x|) := by
    unfold b;rw [←Real.exp_natCast_mul];congr 1;push_cast;ring
  have h3 : a*b=r*Real.exp (v*|x|) := by
    unfold a b;rw [mul_assoc,←Real.exp_add];congr 2;ring
  nlinarith [sq_nonneg (a-b)]

theorem moment_L1 (f : ℝ→ℂ) (hf : Continuous f) {k : ℝ} (D : VolumeDomain f k)
    {v : ℝ} (hv : 2*v<k) : Integrable (fun x=>‖f x‖*Real.exp (v*|x|)) := by
  have hh := (D.int_plus.add D.int_minus).add (integrable_abs_decay (show 0<k-2*v by linarith))
  apply hh.mono' (by fun_prop)
  apply ae_of_all;intro x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),Real.abs_exp]
  have hY := exponential_young v (norm_nonneg (f x)) k x
  have hnn : 0≤‖f x‖*Real.exp (v*|x|) := by positivity
  unfold momentDensity weight
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hY hnn ⊢
    nlinarith [mul_nonneg (sq_nonneg ‖f x‖) (Real.exp_pos (-k*x)).le]
  · rw [abs_of_nonpos hx] at hY hnn ⊢
    rw [show k * -x = -k*x by ring] at hY
    nlinarith [mul_nonneg (sq_nonneg ‖f x‖) (Real.exp_pos (k*x)).le]

def kernel (f : ℝ→ℂ) (z : ℂ) (x : ℝ) := Complex.exp (-Complex.I*(x:ℂ)*z)*f x
def fourierPacket (f : ℝ→ℂ) (z : ℂ) := ∫x : ℝ,kernel f z x
def strip (a : ℝ) := {z : ℂ | |z.im|<a/2}

theorem norm_kernel (f : ℝ→ℂ) (z : ℂ) (x : ℝ) :
    ‖kernel f z x‖ = Real.exp (z.im*x)*‖f x‖ := by
  unfold kernel
  rw [norm_mul,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.mul_im];ring

private theorem im_bound {a : ℝ} {z : ℂ} (hz : z∈strip a) (x : ℝ) :
    z.im*x≤(a/2)*|x| := by
  calc
    _ ≤ |z.im*x| := le_abs_self _
    _ = |z.im| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg _)

private theorem kernel_int {f : ℝ→ℂ} (hf : Continuous f) {a : ℝ} (ha : 0<a)
    (hi : Integrable (fun x=>‖f x‖*Real.exp (a*|x|))) {z : ℂ} (hz : z∈strip a) :
    Integrable (kernel f z) := by
  apply hi.mono' (by unfold kernel;fun_prop)
  apply ae_of_all; intro x
  rw [norm_kernel,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr ((im_bound hz x).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))

private theorem kernel_deriv_bound {f : ℝ→ℂ} {a : ℝ} (ha : 0<a)
    {z : ℂ} (hz : z∈strip a) (x : ℝ) :
    ‖(-Complex.I*(x:ℂ))*kernel f z x‖ ≤ (2/a)*(‖f x‖*Real.exp (a*|x|)) := by
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_kernel]
  have hc : |x|≤(2/a)*Real.exp ((a/2)*|x|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp ((a/2)*|x|)]
  calc
    _ ≤ ((2/a)*Real.exp ((a/2)*|x|))*(Real.exp ((a/2)*|x|)*‖f x‖) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (im_bound hz x)) (norm_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by
      rw [show a*|x|=(a/2)*|x|+(a/2)*|x| by ring,Real.exp_add];ring

theorem packet_analytic {f : ℝ→ℂ} (hf : Continuous f) {a : ℝ} (ha : 0<a)
    (hi : Integrable (fun x=>‖f x‖*Real.exp (a*|x|))) :
    AnalyticOnNhd ℂ (fourierPacket f) (strip a) := by
  have hop : IsOpen (strip a) := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  apply DifferentiableOn.analyticOnNhd _ hop
  intro z hz
  have hbound := hi.const_mul (2/a)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=kernel f) (F':=fun z x=>(-Complex.I*(x:ℂ))*kernel f z x)
    (bound:=fun x=>(2/a)*(‖f x‖*Real.exp (a*|x|))) (hop.mem_nhds hz)
    (Eventually.of_forall (fun z=>by unfold kernel;fun_prop)) (kernel_int hf ha hi hz)
    (by unfold kernel;fun_prop) (ae_of_all _ fun x z h=>kernel_deriv_bound (f:=f) ha h x)
    hbound (ae_of_all _ fun x z _=>by
      unfold kernel
      have hd := ((((hasDerivAt_id z).const_mul (-Complex.I*(x:ℂ))).cexp).mul_const (f x))
      apply hd.congr_deriv
      simp;ring)
  exact he.2.differentiableAt.differentiableWithinAt

theorem real_packet_analytic {f : ℝ→ℂ} (hf : Continuous f) {k : ℝ} (hk : 0<k) (D : VolumeDomain f k) :
    AnalyticOnNhd ℝ (fun p : ℝ=>fourierPacket f (p:ℂ)) univ := by
  intro p _
  have ha : 0<k/4 := by linarith
  have hs : (p:ℂ)∈strip (k/4) := by simp [strip];linarith
  have h := packet_analytic hf ha (moment_L1 f hf D (by linarith)) _ hs
  have hc : AnalyticAt ℝ (fourierPacket f) (p:ℂ) := h.restrictScalars
  exact hc.comp (f:=fun p : ℝ=>(p:ℂ)) (Complex.ofRealCLM.analyticAt p)

end
end LQG.Phenomenology.SpectralDomain

#print axioms LQG.Phenomenology.SpectralDomain.real_packet_analytic
