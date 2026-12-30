import LQG.SpinFoam.FresnelAbel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual 44-dimensional quadratic integration with the 1/2 Taylor
factor and Lebesgue Jacobian under common positive spin scale λ. -/
namespace LQG.SpinFoam.Fresnel
open Complex Matrix Filter Set Finset MeasureTheory Module
open scoped Topology Matrix BigOperators
noncomputable section
variable {n:ℕ}
theorem quad_smul(A:Sq n)(z:ℂ)(x:Fin n→ℂ):quad A (z • x)=z^2*quad A x:=by
  simp only [quad,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intro i _;ring
theorem rvec_smul(r:ℝ)(x:Fin n→ℝ):rvec (r • x)=(r:ℂ) • rvec x:=by
  funext i;simp [rvec,Pi.smul_apply,smul_eq_mul]
def quadraticIntegral(A:Sq 44)(Λ:ℝ):ℂ:=∫x:Fin 44→ℝ,Complex.exp (-(Λ/2:ℝ)*quad A (rvec x))

theorem dilation_44(A:Sq 44){Λ:ℝ}(pos:0<Λ):quadraticIntegral A Λ=(2/(Λ:ℂ))^22*gaussian A:=by
  let r:=Real.sqrt (Λ/2)
  have sq:r^2=Λ/2:=Real.sq_sqrt (by positivity)
  have pow:r^44=(Λ/2)^22:=by rw [←sq,←pow_mul]
  have ch(x:Fin 44→ℝ):Complex.exp (-(Λ/2:ℝ)*quad A (rvec x))=gauss A (r • x):=by
    unfold gauss;rw [rvec_smul,quad_smul,←Complex.ofReal_pow,sq];rw [neg_mul]
  unfold quadraticIntegral;simp_rw [ch]
  rw [Measure.integral_comp_smul_of_nonneg volume (gauss A) r (hR:=Real.sqrt_nonneg _)]
  simp only [finrank_pi, Fintype.card_fin,pow,Complex.real_smul,ofReal_inv,ofReal_pow,ofReal_div,ofReal_ofNat,←inv_pow,inv_div,gaussian]
theorem actual_quadratic_limit(H:Sq 44)(s:symmetric H)(h:∀t,coercive t (damping t H))(det:H.det≠0):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-H).det ∧ ∀Λ:ℝ,0<Λ→
      Tendsto (fun t=>quadraticIntegral (damping t H) Λ) (𝓝[>] 0) (𝓝 ((2/(Λ:ℂ))^22*a)):=by
  obtain ⟨a,an,sq,lim⟩:=abel_gaussian H s h det
  refine ⟨a,an,sq,fun L hL=>?_⟩
  simpa only [fun t=>dilation_44 (damping t H) hL,regulated] using lim.const_mul ((2/(L:ℂ))^22)
#print axioms dilation_44
#print axioms actual_quadratic_limit
end
end LQG.SpinFoam.Fresnel
