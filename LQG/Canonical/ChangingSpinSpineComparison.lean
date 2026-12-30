import LQG.Canonical.ChangingSpinSpineKernel
import LQG.Canonical.ChangingSpinWordMeasure

/-! Uniform comparison of spectral weights on the self-similar descendant
spine with the bare-graph weight. The estimate is uniform in the complex
upper half-plane, not a numerical density comparison at fixed regulator. -/
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

theorem rho_norm (g c r:ℝ) (hr:0<r) : ‖rho g c r hr‖=dn*‖m g c r hr‖:=by
  simp only [rho,ratio,m,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤dn by unfold dn;positivity),mul_comm]
theorem rho_strict (g c r:ℝ) (hr:0<r) : ‖rho g c r hr‖<1:=by
  rw [rho_norm];exact disk g (by simp [spectralZ,hr.ne']) (solves g c r hr 0)
theorem shift_coupling (g c r:ℝ) (hr:0<r) (n:ℕ) :
    ‖sol g c r hr n []*(dn:ℂ)‖≤1:=by
  rw [row_zero,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤dn by unfold dn;positivity)]
  have h:=rho_strict g c r hr
  calc
    _=‖rho g c r hr‖^n*(dn*‖m g c r hr‖):=by ring
    _=‖rho g c r hr‖^(n+1):=by rw [←rho_norm,pow_succ]
    _≤1:=pow_le_one₀ (norm_nonneg _) h.le
theorem norm_compare (g c r:ℝ) (hr:0<r) (n:ℕ):
    ‖sol g c r hr n‖≤((n:ℝ)+1)*‖sol g c r hr 0‖:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have e:=norm_sub_le (S (sol g c r hr n))
      ((sol g c r hr n []*(dn:ℂ)) •sol g c r hr 0)
    rw [S.norm_map,norm_smul] at e
    have b:=mul_le_mul_of_nonneg_right (shift_coupling g c r hr n) (norm_nonneg (sol g c r hr 0))
    rw [next];push_cast;linarith only [e,ih,b]
theorem im_compare (g c r:ℝ) (hr:0<r) (n:ℕ) :
    (sol g c r hr n (spine n)).im≤((n:ℝ)+1)^2*(m g c r hr).im:=by
  have a:=source_im g c r (solves g c r hr n)
  have b:=source_im g c r (solves g c r hr 0)
  rw [ket_eval] at a b
  change (sol g c r hr n (spine n)).im≤((n:ℝ)+1)^2*(sol g c r hr 0 (spine 0)).im
  rw [a,b]
  have g':=sq_le_sq' (by have hn:=norm_nonneg (sol g c r hr n)
                          have hp:0≤((n:ℝ)+1)*‖sol g c r hr 0‖:=by positivity
                          linarith only [hn,hp]) (norm_compare g c r hr n)
  nlinarith only [mul_le_mul_of_nonneg_left g' hr.le]
theorem poisson_compare (g:ℝ) (n:ℕ) (μ ν:Measure ℝ)
    (hc:WordLaw.StieltjesAt g (spine n) μ) (hb:Stieltjes g ν) (c r:ℝ) (hr:0<r) :
    (∫t,poisson c r t ∂μ)≤((n:ℝ)+1)^2*(∫t,poisson c r t ∂ν):=by
  obtain ⟨u,hu,eu⟩:=hc c r hr; obtain ⟨v,hv,ev⟩:=hb c r hr
  have nz:(spectralZ c r).im≠0:=by simp [spectralZ,hr.ne']
  have A:=unique g nz (solves g c r hr n) hu
  have B:=unique g nz (solves g c r hr 0) hv
  rw [←eu,←ev,←A,←B];exact im_compare g c r hr n
#print axioms norm_compare
#print axioms poisson_compare
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
