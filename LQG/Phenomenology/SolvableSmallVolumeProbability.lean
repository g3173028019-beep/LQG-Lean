import LQG.Phenomenology.PositiveFrequencyObstruction
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # Bounded small-volume probabilities versus unbounded volume means
Craig–Singh arXiv:1306.6142, Eqs. (34)–(38), (49)–(53). In the
physical spectral normalization d k, a state and each volume analyzing
mode are L². Time multiplies the spectral data by exp(iα|k|φ).
For *all* such pairs the matrix coefficient decays at either end of
clock time, including states without a first volume moment. The
spectral resolution identifying these analyzing modes with the actual
ν=4λn volume eigenvectors is physical input, not a new Jacobi theorem.
-/
namespace LQG.Phenomenology.SolvableProb
open LQG.Phenomenology.SpectralDomain MeasureTheory Set Filter Topology
open scoped FourierTransform BigOperators
noncomputable section

structure SpectralL2 (f : ℝ→ℂ) : Prop where
  meas : AEStronglyMeasurable f
  square : Integrable (fun x=>‖f x‖^2)

/-- Here g is a bra profile (for the real symmetric sLQC kernel it is
eₖ(ν) itself); no fourth-moment or Fourier decay assumption is needed. -/
theorem paired_integrable {f g : ℝ→ℂ} (hf : SpectralL2 f) (hg : SpectralL2 g) :
    Integrable (fun x=>g x*f x) := by
  apply (hg.square.add hf.square).mono' (hg.meas.mul hf.meas)
  apply Eventually.of_forall
  intro x
  change ‖g x*f x‖≤‖g x‖^2+‖f x‖^2
  rw [norm_mul]
  nlinarith [sq_nonneg (‖g x‖-‖f x‖),sq_nonneg ‖g x‖,sq_nonneg ‖f x‖]

theorem unit_branch (t p : ℝ) : ‖branch t p‖=1 := by
  unfold branch;rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

def amp (h : ℝ→ℂ) (t : ℝ) := ∫ p : ℝ,branch t |p| *h p

def linearAmp (h : ℝ→ℂ) (t : ℝ) := ∫ p : ℝ,branch t p*h p

theorem linear_fourier (h : ℝ→ℂ) (t : ℝ) :
    linearAmp h t=𝓕 h (-t/(2*Real.pi)) := by
  unfold linearAmp branch
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]

theorem linear_both (h : ℝ→ℂ) :
    Tendsto (linearAmp h) atTop (𝓝 0) ∧ Tendsto (linearAmp h) atBot (𝓝 0) := by
  let C:=2*Real.pi
  have hc : 0<C := by dsimp [C];positivity
  have h1 : Tendsto (fun t:ℝ=> -t/C) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const hc).mono_right atBot_le_cocompact
  have h2 : Tendsto (fun t:ℝ=> -t/C) atBot (cocompact ℝ) :=
    (tendsto_neg_atBot_atTop.atTop_div_const hc).mono_right atTop_le_cocompact
  have he : linearAmp h=(𝓕 h) ∘ fun t=> -t/C := funext (linear_fourier h)
  rw [he]
  exact ⟨(Real.zero_at_infty_fourier h).comp h1,(Real.zero_at_infty_fourier h).comp h2⟩

theorem linear_integrable {h : ℝ→ℂ} (hh : Integrable h) (t : ℝ) :
    Integrable (fun p=>branch t p*h p) := by
  apply hh.bdd_mul (c:=1)
  · exact (continuous_iff_continuousAt.mpr (fun p=>(branch_analytic t p trivial).continuousAt)).aestronglyMeasurable
  · exact Eventually.of_forall fun p=>(unit_branch t p).le

def posPart (h : ℝ→ℂ) := (Ici (0:ℝ)).indicator h
def negPart (h : ℝ→ℂ) := (Iio (0:ℝ)).indicator h

theorem split_exact {h : ℝ→ℂ} (hh : Integrable h) (t : ℝ) :
    amp h t=linearAmp (posPart h) t+linearAmp (negPart h) (-t) := by
  unfold amp linearAmp
  have hp : Integrable (posPart h):=hh.indicator measurableSet_Ici
  have hn : Integrable (negPart h):=hh.indicator measurableSet_Iio
  rw [←integral_add (linear_integrable hp t) (linear_integrable hn (-t))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  rcases le_or_gt 0 p with hp|hp
  · simp [posPart,negPart,Set.indicator_of_mem,Set.indicator_of_notMem,hp,not_lt.mpr hp,abs_of_nonneg hp]
  · simp [posPart,negPart,Set.indicator_of_mem,Set.indicator_of_notMem,hp,not_le.mpr hp,abs_of_neg hp,branch]

theorem amp_both {h : ℝ→ℂ} (hh : Integrable h) :
    Tendsto (amp h) atTop (𝓝 0) ∧ Tendsto (amp h) atBot (𝓝 0) := by
  have hp:=linear_both (posPart h)
  have hn:=linear_both (negPart h)
  have he : amp h=fun t=>linearAmp (posPart h) t+linearAmp (negPart h) (-t) := funext (split_exact hh)
  rw [he]
  exact ⟨by simpa [Function.comp_def] using hp.1.add (hn.2.comp tendsto_neg_atTop_atBot),
    by simpa [Function.comp_def] using hp.2.add (hn.1.comp tendsto_neg_atBot_atTop)⟩

def smallProbability (s : Finset ℤ) (e : ℤ→ℝ→ℂ) (f : ℝ→ℂ) (α φ : ℝ) :=
  ∑n ∈ s,‖amp (fun p=>e n p*f p) (α*φ)‖^2

theorem finite_volume_decays (s : Finset ℤ) {e : ℤ→ℝ→ℂ} {f : ℝ→ℂ} {α : ℝ}
    (hα : 0<α) (hf : SpectralL2 f) (he : ∀n∈s,SpectralL2 (e n)) :
    Tendsto (smallProbability s e f α) atTop (𝓝 0) ∧
    Tendsto (smallProbability s e f α) atBot (𝓝 0) := by
  have h (n) (hn : n∈s) := amp_both (paired_integrable hf (he n hn))
  have ht : Tendsto (fun t:ℝ=>α*t) atTop atTop := (tendsto_const_mul_atTop_of_pos hα).2 tendsto_id
  have hb : Tendsto (fun t:ℝ=>α*t) atBot atBot := (tendsto_const_mul_atBot_of_pos hα).2 tendsto_id
  constructor
  · unfold smallProbability
    simpa [Function.comp_def] using tendsto_finsetSum s (fun n hn=>(((h n hn).1.comp ht).norm).pow 2)
  · unfold smallProbability
    simpa [Function.comp_def] using tendsto_finsetSum s (fun n hn=>(((h n hn).2.comp hb).norm).pow 2)

end
end LQG.Phenomenology.SolvableProb

#print axioms LQG.Phenomenology.SolvableProb.amp_both
#print axioms LQG.Phenomenology.SolvableProb.finite_volume_decays
