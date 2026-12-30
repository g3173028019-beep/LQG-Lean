import LQG.Phenomenology.ChiralVolumeDomainTest
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # A genuine positive-frequency packet with an infinite volume moment
A positive-momentum exponential spectral profile yields a simple rational
coordinate-space packet, with finite nonzero Klein–Gordon norm and finite
scalar momentum. Its exact derivative's algebraic tail violates the
positive exponential volume moment. This is not a failure of the unitary
clock evolution or of the effective massless bounce. Fourier factors
common to the norm and momentum are omitted from both consistently.
-/
namespace LQG.Phenomenology.PacketWitness

open MeasureTheory Set LQG.Phenomenology.SolvableLQC
noncomputable section

def seed (a : ℝ) (x : ℝ) : ℂ := ((a:ℂ)-Complex.I*(x:ℂ))⁻¹
def seedD (a : ℝ) (x : ℝ) : ℂ := Complex.I/((a:ℂ)-Complex.I*(x:ℂ))^2

/-- Actual half-line synthesis: no negative-frequency completion or
Gaussian continuation beyond k=0 is used. -/
theorem positive_synthesis {a : ℝ} (ha : 0<a) (x : ℝ) :
    (∫ k : ℝ in Ioi 0,Complex.exp ((-(a:ℂ)+Complex.I*(x:ℂ))*(k:ℂ)))=seed a x := by
  have hneg : (-(a:ℂ)+Complex.I*(x:ℂ)).re<0 := by simp [Complex.mul_re,ha]
  rw [integral_exp_mul_complex_Ioi hneg]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,show -(a:ℂ)+Complex.I*(x:ℂ) = -((a:ℂ)-Complex.I*(x:ℂ)) by ring]
  change -1 / -((a:ℂ)-Complex.I*(x:ℂ)) = ((a:ℂ)-Complex.I*(x:ℂ))⁻¹
  rw [neg_div_neg_eq,one_div]

theorem denom_nonzero {a : ℝ} (ha : 0<a) (x : ℝ) : (a:ℂ)-Complex.I*(x:ℂ)≠0 := by
  intro h;have he:=congrArg Complex.re h;simp [Complex.mul_re] at he;linarith

theorem actual_seed_deriv {a : ℝ} (ha : 0<a) (x : ℝ) : HasDerivAt (seed a) (seedD a x) x := by
  have hR : HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 x := by simpa using! Complex.ofRealCLM.hasDerivAt (x:=x)
  have h := ((hasDerivAt_const x (a:ℂ)).sub (hR.const_mul Complex.I))
  apply (h.inv (denom_nonzero ha x)).congr_deriv
  simp [seedD]

theorem tail_weight (a x : ℝ) :
    weight (seedD a) x = 1/(a^2+x^2)^2 := by
  unfold weight seedD
  rw [norm_div,Complex.norm_I,norm_pow,div_pow,Complex.sq_norm]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Both moments are spectral moments of the positive-frequency state;
their ratio gives the normalized mean scalar momentum (units ℏ=1). -/
theorem spectral_norm_momentum {a : ℝ} (ha : 0<a) :
    (2*∫ k : ℝ in Ioi 0,k*Real.exp (-(2*a*k)))=1/(2*a^2) ∧
    (2*∫ k : ℝ in Ioi 0,k^2*Real.exp (-(2*a*k)))=1/(2*a^3) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℝ)) (r:=2*a) (by norm_num) (by positivity)
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(3:ℝ)) (r:=2*a) (by norm_num) (by positivity)
  have g2 := Real.Gamma_nat_eq_factorial 1
  have g3 := Real.Gamma_nat_eq_factorial 2
  norm_num at g2 g3
  norm_num [g2,g3,Real.rpow_natCast] at h1 h2
  constructor
  · rw [h1];field_simp [ha.ne']
  · rw [h2];field_simp [ha.ne']

theorem tail_floor {a κ : ℝ} (ha : 0<a) (hk : 0<κ) {x : ℝ} (hx : a<x) :
    κ^4/96 ≤ momentDensity (seedD a) κ x := by
  have hxp := ha.trans hx
  have hd : 0<(a^2+x^2)^2 := by positivity
  have hax : a^2+x^2≤2*x^2 := by nlinarith [mul_nonneg (by linarith : 0≤x-a) (by linarith : 0≤x+a)]
  have hsq : (a^2+x^2)^2≤4*x^4 := by nlinarith [sq_le_sq' (by nlinarith [sq_nonneg a,sq_nonneg x] : -(2*x^2)≤a^2+x^2) hax]
  have hE := Real.pow_div_factorial_le_exp (κ*x) (mul_pos hk hxp).le 4
  norm_num [Nat.factorial] at hE
  unfold momentDensity
  rw [tail_weight,one_div_mul_eq_div,le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0≤κ^4)]

theorem no_positive_volume_moment {a κ : ℝ} (ha : 0<a) (hk : 0<κ) :
    ¬Integrable (momentDensity (seedD a) κ) := by
  intro hi
  have h0 : 0<κ^4/96 := by positivity
  have hI : IntegrableOn (fun _ : ℝ=>κ^4/96) (Ioi a) := by
    apply hi.integrableOn.mono' aestronglyMeasurable_const
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx=>?_
    rw [Real.norm_eq_abs,abs_of_pos h0]
    exact tail_floor ha hk hx
  rcases (integrableOn_const_iff (C:=κ^4/96)).mp hI with he|hm
  · simp [h0.ne'] at he
  · simp at hm

end
end LQG.Phenomenology.PacketWitness

#print axioms LQG.Phenomenology.PacketWitness.positive_synthesis
#print axioms LQG.Phenomenology.PacketWitness.no_positive_volume_moment
