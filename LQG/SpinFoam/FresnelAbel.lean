import LQG.SpinFoam.FresnelBranch
import Mathlib.Topology.Instances.Matrix

/-! Boundary value of an arbitrary dissipative, nonsingular, complex
symmetric quadratic form on real coordinates. This is the actual
Bochner integral with εI damping; no prescribed determinant branch. -/
namespace LQG.SpinFoam.Fresnel
open Complex Matrix Filter Set Finset MeasureTheory
open scoped Topology Matrix BigOperators
noncomputable section
variable {n:ℕ}
def regulated(H:Sq n)(δ:ℝ):ℂ:=gaussian (damping δ H)
theorem damp_symm(H:Sq n)(s:symmetric H)(δ:ℝ):symmetric (damping δ H):=by
  intro i j;simp only [damping,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases e:i=j
  · subst j;rfl
  · simp [e,Ne.symm e,s i j]
theorem damp_zero(H:Sq n):damping 0 H= -H:=by simp [damping]
theorem damping_cont(H:Sq n):Continuous (fun t:ℝ=>damping t H):=by unfold damping;fun_prop
theorem gauss_in_matrix(x:Fin n→ℝ):Continuous (fun A:Sq n=>gauss A x):=by
  unfold gauss quad mulVec dotProduct;fun_prop
theorem regulated_cont(H:Sq n)(h:∀t,coercive t (damping t H)):ContinuousOn (regulated H) (Ioi 0):=by
  intro t tp;have ht:0<t:=tp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (F:=fun u=>gauss (damping u H)) (bound:=fun x:Fin n→ℝ=>∏i,Real.exp (-(t/2)*(x i)^2))
  · apply Eventually.of_forall;intro a
    have c:Continuous (gauss (damping a H)):=by unfold gauss quad rvec mulVec dotProduct;fun_prop
    exact c.aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show t/2<t by linarith)] with a pa
    apply ae_of_all;intro x
    apply gauss_bound (δ:=t/2)
    intro z;exact (mul_le_mul_of_nonneg_right pa.le (mass_nonneg z)).trans (h a z)
  · exact Integrable.fintype_prod (ι:=Fin n) (μ:=fun _=>(volume:Measure ℝ)) (f:=fun _ (r:ℝ)=>Real.exp (-(t/2)*r^2)) (fun _=>integrable_exp_neg_mul_sq (by linarith))
  · apply ae_of_all;intro x;exact ((gauss_in_matrix x).comp (damping_cont H)).continuousAt
theorem regulated_sq_limit(H:Sq n)(s:symmetric H)(h:∀t,coercive t (damping t H))(det:H.det≠0):
    Tendsto (fun t=>regulated H t ^ 2) (𝓝[>] 0) (𝓝 ((↑Real.pi:ℂ)^n/(-H).det)):=by
  have nz:(-H).det≠0:=by rw [Matrix.det_neg];exact mul_ne_zero (pow_ne_zero _ (by norm_num)) det
  have lc:Tendsto (fun t:ℝ=>(damping t H).det) (𝓝[>] 0) (𝓝 (-H).det):=by
    simpa only [damp_zero] using ((damping_cont H).matrix_det.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ((tendsto_const_nhds (x:=(↑Real.pi:ℂ)^n)).div lc nz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply Eq.symm;apply (eq_div_iff (det_nonzero_of_coercive ht _ (h t))).mpr
  exact gaussian_det ht _ (damp_symm H s t) (h t)
theorem abel_gaussian(H:Sq n)(s:symmetric H)(h:∀t,coercive t (damping t H))(det:H.det≠0):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^n/(-H).det ∧ Tendsto (regulated H) (𝓝[>] 0) (𝓝 a):=by
  have nz:(-H).det≠0:=by rw [Matrix.det_neg];exact mul_ne_zero (pow_ne_zero _ (by norm_num)) det
  have q:(↑Real.pi:ℂ)^n/(-H).det≠0:=div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) nz
  obtain ⟨a,sq,lim⟩:=abel_branch (regulated H) q (regulated_cont H h) (regulated_sq_limit H s h det)
  refine ⟨a,?_,sq,lim⟩;intro e;apply q;rw [←sq,e];norm_num
#print axioms regulated_sq_limit
#print axioms abel_gaussian
end
end LQG.SpinFoam.Fresnel
