import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! # A domain test for the positive-frequency cosmological clock
For the real-analytic spectral representatives here, the two branches of
exp(i t |p|) cannot both analytically continue the same nonzero packet at
two times. This proves an ordinary-function version of the analytic
mechanism in W. Kamiński, arXiv:1906.07554, §3, from the identity theorem.
The version with one-sided distributional boundary values, the spectral
transform for general Jacobi operators, and the high-volume tails of a
given physical state are not axioms or conclusions of this file.
-/
namespace LQG.Phenomenology.SpectralDomain

open Filter Topology MeasureTheory Set
noncomputable section

def branch (t p : ℝ) : ℂ := Complex.exp (Complex.I*(t:ℂ)*(p:ℂ))

theorem branch_analytic (t : ℝ) : AnalyticOnNhd ℝ (branch t) univ := by
  intro p _
  have h : AnalyticAt ℝ (fun x : ℝ=>Complex.I*(t:ℂ)*(x:ℂ)) p :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt p)
  have he : AnalyticAt ℝ Complex.exp (Complex.I*(t:ℂ)*(p:ℂ)) := analyticAt_cexp.restrictScalars
  have hh := he.comp (f:=fun x : ℝ=>Complex.I*(t:ℂ)*(x:ℂ)) h
  exact hh

theorem branches_separate {t : ℝ} (ht : t≠0) : branch t ≠ branch (-t) := by
  intro he
  have h:=congrFun he (Real.pi/(2*t))
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
  have z1 : Complex.I*(t:ℂ)*((Real.pi/(2*t):ℝ):ℂ)=(Real.pi/2:ℂ)*Complex.I := by
    push_cast;field_simp [ht']
  have z2 : Complex.I*((-t:ℝ):ℂ)*((Real.pi/(2*t):ℝ):ℂ)= -((Real.pi/2:ℂ)*Complex.I) := by
    push_cast;field_simp [ht']
  simp only [branch,z1,z2,Complex.exp_neg,Complex.exp_pi_div_two_mul_I] at h
  have hh := congrArg Complex.im h
  norm_num at hh

/-- Direct analytic version with equality only a.e. in the spectral measure.
A positive-frequency trajectory can still exist; what cannot coexist is
the **two-time spectral regularity** posited in this statement. -/
theorem two_times {f g : ℝ→ℂ} {t : ℝ} (ht : t≠0)
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (he : g =ᵐ[volume] fun p=>branch t (|p|) * f p) : f=0 ∧ g=0 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun p=>(hf p trivial).continuousAt)
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun p=>(hg p trivial).continuousAt)
  have cb : Continuous (branch t) := continuous_iff_continuousAt.mpr (fun p=>(branch_analytic t p trivial).continuousAt)
  have hh := Measure.eq_of_ae_eq he cg ((cb.comp continuous_abs).mul cf)
  have pos : g=fun p=>branch t p*f p := by
    apply hg.eq_of_eventuallyEq ((branch_analytic t).mul hf) (z₀:=(1:ℝ))
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with p hp
    simpa [abs_of_pos (show 0<p from hp)] using congrFun hh p
  have neg : g=fun p=>branch (-t) p*f p := by
    apply hg.eq_of_eventuallyEq ((branch_analytic (-t)).mul hf) (z₀:=(-1:ℝ))
    filter_upwards [Iio_mem_nhds (by norm_num : (-1:ℝ)<0)] with p hp
    simpa [branch,abs_of_neg (show p<0 from hp)] using congrFun hh p
  have hp (p : ℝ) : (branch t p-branch (-t) p)*f p=0 := by
    rw [sub_mul,←congrFun pos p,←congrFun neg p,sub_self]
  have sep : ∃x,branch t x-branch (-t) x≠0 := by
    by_contra! h
    exact branches_separate ht (funext fun x=>sub_eq_zero.mp (h x))
  obtain ⟨a,ha⟩:=sep
  have cg0 := (branch_analytic (-t) a trivial).continuousAt
  have hh0 := (branch_analytic t a trivial).continuousAt.sub cg0
  have hn := hh0.eventually_ne ha
  have hf0 : f=0 := by
    apply hf.eq_of_eventuallyEq analyticOnNhd_const (z₀:=a)
    filter_upwards [hn] with x hx
    exact (mul_eq_zero.mp (hp x)).resolve_left hx
  refine ⟨hf0,?_⟩
  rw [pos,hf0]
  funext p;simp

/-- A one-sided exact spectrum and a real-analytic spectral representative
can coexist only for the zero representative. No numerical tails are
rounded to zero. -/
theorem halfline_analytic_zero {f : ℝ→ℂ} (hf : AnalyticOnNhd ℝ f univ)
    (h : ∀ p<0, f p=0) : f=0 := by
  apply hf.eq_of_eventuallyEq analyticOnNhd_const (z₀:=(-1:ℝ))
  filter_upwards [Iio_mem_nhds (by norm_num : (-1:ℝ)<0)] with p hp
  exact h p hp

end
end LQG.Phenomenology.SpectralDomain

#print axioms LQG.Phenomenology.SpectralDomain.two_times
