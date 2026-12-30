import LQG.Kinematics.FluxSpectralClosure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Exact strong generator domain of one genuine graph-Haar edge translation.
The uniform chord bound supplies the square-summable dominator even when the
spin is unbounded. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open Filter LQG.Kinematics.Diagonal
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [Fintype E] [DecidableEq E]
def slopePhase (w t : ℝ) : ℂ := (t : ℂ)⁻¹ * (Flux.oscillator w t-1)
theorem phase_limit (w : ℝ) :
    Tendsto (slopePhase w) (𝓝[≠] 0) (𝓝 ((w : ℂ)*Complex.I)) := by
  change Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * (Flux.oscillator w t-1)) _ _
  simpa only [zero_add,Flux.oscillator,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,
    Complex.real_smul,Complex.ofReal_inv,slopePhase] using (Flux.oscillator_tangent w).tendsto_slope_zero

theorem phase_bound (w t : ℝ) : ‖slopePhase w t‖ ≤ ‖w‖ := by
  by_cases h : t=0
  · simp [h,slopePhase]
  have chord : ‖Flux.oscillator w t-1‖ ≤ ‖w‖*‖t‖ := by
    convert Real.norm_exp_I_mul_ofReal_sub_one_le (x := w*t) using 1
    · unfold Flux.oscillator; rw [Complex.ofReal_mul]; ring_nf
    · rw [norm_mul]
  rw [slopePhase,norm_mul,norm_inv,Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹ * (‖w‖*‖t‖) := by gcongr
    _ = _ := by field_simp [norm_ne_zero_iff.mpr h]

theorem bound_error (w t : ℝ) (c : ℂ) :
    ‖(slopePhase w t - (w : ℂ)*Complex.I)*c‖^2 ≤ 4 * ‖(w : ℂ)*c‖^2 := by
  have h : ‖slopePhase w t - (w : ℂ)*Complex.I‖ ≤ 2*‖w‖ := calc
    _ ≤ ‖slopePhase w t‖+‖(w : ℂ)*Complex.I‖ := norm_sub_le _ _
    _ ≤ ‖w‖+‖w‖ := add_le_add (phase_bound _ _) (by simp)
    _ = _ := by ring
  rw [norm_mul,norm_mul,Complex.norm_real]
  calc
    _ ≤ (2*‖w‖*‖c‖)^2 := by gcongr
    _ = _ := by ring

/-- Common generator theorem for a diagonal Hilbert-basis action, without a
countability hypothesis on the Hilbert basis. -/
theorem strong_diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι:Type*} (b:HilbertBasis ι ℂ H) (w:ι→ℝ) (U:ℝ→H→H)
    (coeff:∀ i t x, inner ℂ (b i) (U t x)=Flux.oscillator (w i) t * inner ℂ (b i) x)
    (x y:H) :
    HasDerivAt (fun t=>U t x) (Complex.I • y) 0 ↔ Matches b w x y := by
  constructor
  · intro h s
    have h1 := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) (b s)) h
    simp only [inner_zero_left,add_zero,inner_smul_right,coeff] at h1
    have h2 := (Flux.oscillator_tangent (w s)).mul_const (inner ℂ (b s) x)
    have eq := h1.unique h2
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [eq]; ring
  · intro h
    let c (s : ι) (v : H) := inner ℂ (b s) v
    let d (t : ℝ) : H := t⁻¹ • (U t x-U 0 x)-Complex.I • y
    have hc (s : ι) : c s y = (w s : ℂ)*c s x := by
      simpa only [c] using h s
    have cf (t : ℝ) (s : ι) :
        c s (d t) = (slopePhase (w s) t-(w s : ℂ)*Complex.I)*c s x := by
      have e0 : Flux.oscillator (w s) 0 = 1 := by simp [Flux.oscillator]
      simp only [c,d,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_sub_right,inner_smul_right,
        coeff,e0,one_mul,Complex.ofReal_inv,slopePhase]
      change _ - Complex.I * c s y = _
      rw [hc]
      change ((t⁻¹:ℝ):ℂ) * (Flux.oscillator (w s) t * c s x-c s x) -
        Complex.I * ((w s : ℂ)*c s x) = _
      rw [Complex.ofReal_inv]; ring
    have hb : Summable fun s => 4 * ‖c s y‖^2 := by
      simpa only [c] using (b.summable_norm_inner_sq y).mul_left 4
    have tend (s : ι) : Tendsto (fun t => ‖c s (d t)‖^2) (𝓝[≠] 0) (𝓝 0) := by
      simp_rw [cf]
      simpa using (((phase_limit (w s)).sub_const ((w s : ℂ)*Complex.I)).mul_const (c s x)).norm.pow 2
    have bound : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ s, ‖‖c s (d t)‖^2‖ ≤ 4 * ‖c s y‖^2 := by
      apply Eventually.of_forall; intro t s
      rw [Real.norm_of_nonneg (sq_nonneg _),cf,hc]; apply bound_error
    have hsum := tendsto_tsum_of_dominated_convergence (g := fun _ : ι => (0:ℝ)) hb tend bound
    have hnorm : Tendsto (fun t => ‖d t‖^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [c,b.tsum_norm_inner_sq,tsum_zero] using hsum
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
    simpa only [d,zero_add,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).comp hnorm

/-- Exact maximal differentiability domain for the genuine graph-Haar edge action. -/
theorem hasDerivAt_iff_flux (e : E) (x y : Space E) :
    HasDerivAt (fun t => flow e t x) (Complex.I • y) 0 ↔ Matches (basis E) (weightAt e) x y :=
  strong_diagonal (basis E) (weightAt e) (fun t v=>flow e t v)
    (fun s t v=>by simpa only [basis_apply] using flow_coefficients e t v s) x y

theorem differentiable_iff_domain (e : E) (x : Space E) :
    DifferentiableAt ℝ (fun t => flow e t x) 0 ↔ x ∈ (electric e).domain := by
  constructor
  · intro h
    let y := (-Complex.I) • deriv (fun t => flow e t x) 0
    have eq : Complex.I • y = deriv (fun t => flow e t x) 0 := by
      simp [y,smul_smul,Complex.I_mul_I]
    refine ⟨y,(hasDerivAt_iff_flux e x y).mp ?_⟩
    rw [eq]; exact h.hasDerivAt
  · rintro ⟨y,hy⟩; exact ((hasDerivAt_iff_flux e x y).mpr hy).differentiableAt

#print axioms hasDerivAt_iff_flux
#print axioms differentiable_iff_domain
end LQG.Kinematics.Graph.Spin.PW
