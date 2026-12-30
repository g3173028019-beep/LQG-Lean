import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import LQG.Kinematics.RepairHeronElapsedDomain

/-! Analytic positive square-root clock Taylor expansion from the prior
instantaneous-rate proof. All coefficients are the actual derivatives
of exp(-i a sqrt(z)) on the positive spectral collar. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open scoped InnerProductSpace LinearPMap
open Set

def clockScalar (a:ℝ) (z:ℂ) : ℂ :=
  Complex.exp (-Complex.I*(a:ℂ)*(z ^ ((1/2:ℝ):ℂ)))

def clockCoeff (a c : ℝ) (k:ℕ) : ℂ :=
  (k.factorial:ℂ)⁻¹ * iteratedDeriv k (clockScalar a) (c:ℂ)

def clockMajorant (A c r : ℝ) : ℝ :=
  Real.exp (A*Real.sqrt (c+r))

private theorem ball_slit {c r:ℝ} (h:r<c) {z:ℂ} (hz:z∈Metric.closedBall (c:ℂ) r) :
    z∈Complex.slitPlane := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hh := (Complex.abs_re_le_norm (z-(c:ℂ))).trans hz
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hh
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hh.1]))

private theorem clockDifferentiable {a c r:ℝ} (h:r<c) :
    DifferentiableOn ℂ (clockScalar a) (Metric.closedBall (c:ℂ) r) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold clockScalar
  exact ((differentiableAt_const _).mul
    ((show DifferentiableAt ℂ (fun z:ℂ=>z) z from differentiableAt_id).cpow_const (ball_slit h hz))).cexp

private theorem clock_circle_bound {a A c r:ℝ} (ha:|a|≤A) (hc:0<c)
    {z:ℂ} (hz:z∈Metric.closedBall (c:ℂ) r) :
    ‖clockScalar a z‖≤clockMajorant A c r := by
  have hz0 : ‖z‖≤c+r := by
    have h := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at h
    calc
      ‖z‖=‖z-(c:ℂ)+(c:ℂ)‖ := by rw [sub_add_cancel]
      _≤‖z-(c:ℂ)‖+‖(c:ℂ)‖ := norm_add_le _ _
      _≤r+c := by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]; linarith
      _=_ := add_comm _ _
  unfold clockScalar clockMajorant
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    _≤‖(-Complex.I)*(a:ℂ)*(z^((1/2:ℝ):ℂ))‖ := Complex.re_le_norm _
    _=|a| *Real.sqrt ‖z‖ := by
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_cpow_real,Real.sqrt_eq_rpow]
    _≤_ := mul_le_mul ha (Real.sqrt_le_sqrt hz0) (Real.sqrt_nonneg _) ((abs_nonneg a).trans ha)

theorem clockCoefficient_bound {a A c r:ℝ} (ha:|a|≤A) (hr:0<r) (hc:r<c) (k:ℕ) :
    ‖clockCoeff a c k‖≤clockMajorant A c r/r^k := by
  have hf := (clockDifferentiable (a:=a) hc).diffContOnCl_ball Subset.rfl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf
    (fun z hz => clock_circle_bound ha (hr.trans hc) (Metric.sphere_subset_closedBall hz))
  unfold clockCoeff
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hk : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk.le)
  calc
    _≤(k.factorial:ℝ)⁻¹*((k.factorial:ℝ)*clockMajorant A c r/r^k) := by
      exact mul_le_mul_of_nonneg_left (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        k hr hf (fun z hz => clock_circle_bound ha (hr.trans hc) (Metric.sphere_subset_closedBall hz)))
        (inv_nonneg.mpr hk.le)
    _=_ := by field_simp

theorem clockTaylor_hasSum {a c r:ℝ} (hr:0<r) (hc:r<c)
    {z:ℂ} (hz:‖z-(c:ℂ)‖<r) :
    HasSum (fun k:ℕ=>clockCoeff a c k*(z-(c:ℂ))^k) (clockScalar a z) := by
  have hf := (clockDifferentiable (a:=a) hc).mono Metric.ball_subset_closedBall
  have hz' : z∈Metric.ball (c:ℂ) r := by rwa [Metric.mem_ball,dist_eq_norm]
  convert Complex.hasSum_taylorSeries_on_ball hf hz' with k
  unfold clockCoeff
  simp only [smul_eq_mul]
  ring

/-- The old uniform geometric error is derived from the Cauchy bound,
not given as a hypothesis. -/
theorem clockTaylor_error {a A c d r:ℝ} (ha:|a|≤A) (hd:0≤d) (hdr:d<r) (hc:r<c)
    {z:ℂ} (hz:‖z-(c:ℂ)‖≤d) (n:ℕ) :
    ‖clockScalar a z-∑ k∈Finset.range (n+1), clockCoeff a c k*(z-(c:ℂ))^k‖≤
      clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹ := by
  let f (k:ℕ):ℂ := clockCoeff a c k*(z-(c:ℂ))^k
  let q := d/r
  have hr : 0<r := hd.trans_lt hdr
  have hq0 : 0≤q := div_nonneg hd hr.le
  have hq1 : q<1 := (div_lt_one₀ hr).mpr hdr
  have hnorm (k:ℕ) : ‖f k‖≤clockMajorant A c r*q^k := by
    unfold f q
    rw [norm_mul,norm_pow,div_pow]
    have hk := clockCoefficient_bound ha hr hc k
    calc
      _≤(clockMajorant A c r/r^k)*d^k := mul_le_mul hk
        (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity) (by unfold clockMajorant; positivity)
      _=_ := by ring
  have hg : Summable (fun k:ℕ=>clockMajorant A c r*q^k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum := (clockTaylor_hasSum (a:=a) hr hc (hz.trans_lt hdr))
  have hfn : Summable (fun k=>‖f k‖) := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hnorm hg
  have hfn' : Summable (fun k=>‖f (k+(n+1))‖) := (summable_nat_add_iff (n+1)).mpr hfn
  have hrem : clockScalar a z-∑ k∈Finset.range (n+1), f k =
      ∑' k:ℕ, f (k+(n+1)) := by
    rw [← hsum.tsum_eq,← hsum.summable.sum_add_tsum_nat_add (n+1)]
    abel
  change ‖clockScalar a z-∑ k∈Finset.range (n+1), f k‖≤_
  rw [hrem]
  have hsum2 : Summable (fun k:ℕ=>clockMajorant A c r*q^(n+1)*q^k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc
    _≤∑' k:ℕ, ‖f (k+(n+1))‖ := norm_tsum_le_tsum_norm hfn'
    _≤∑' k:ℕ, clockMajorant A c r*q^(n+1)*q^k := hfn'.tsum_le_tsum
      (fun k=>by
        have hh := hnorm (k+(n+1))
        rw [pow_add,mul_comm (q^k) (q^(n+1)),← mul_assoc] at hh
        exact hh) hsum2
    _=_ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1]


section Operator
open LQG.Kinematics.HilbertGraphInverse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem clockScalar_pos_square (a y:ℝ) (hy:0≤y) :
    clockScalar a ((y:ℂ)^2)=Complex.exp (-Complex.I*(a:ℂ)*(y:ℂ)) := by
  unfold clockScalar
  have h : ((y:ℂ)^2)^((1/2:ℝ):ℂ)=(y:ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_cpow (sq_nonneg y),← Real.sqrt_eq_rpow,
      Real.sqrt_sq hy]
  rw [h]

/-- Transfer the actual scalar Taylor estimate through the true bounded
self-adjoint generator via Mathlib's continuous functional calculus.
The given compact collar is the designated original positive band;
there is no assumption on the clock's polynomial error. -/
theorem operatorClockTaylor (K:H→L[ℂ]H) (hK:Symmetric K) (a A c d r:ℝ)
    (ha:|a|≤A) (hd:0≤d) (hdr:d<r) (hc:r<c)
    (hcollar:∀ z∈spectrum ℂ K, 0≤z.re ∧ ‖z^2-(c:ℂ)‖≤d)
    (n:ℕ) :
    ‖NormedSpace.exp ((-Complex.I*(a:ℂ)) • K)-
      ∑ k∈Finset.range (n+1), clockCoeff a c k • (K*K-(c:ℂ) • 1)^k‖≤
      clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹ := by
  let F (z:ℂ) := Complex.exp (-Complex.I*(a:ℂ)*z)
  let G (z:ℂ) := z^2-(c:ℂ)
  let p (z:ℂ) := ∑ k∈Finset.range (n+1), clockCoeff a c k*G z^k
  have hsa : IsSelfAdjoint K := LinearMap.IsSymmetric.clm_adjoint_eq hK
  have hn : IsStarNormal K := hsa.isStarNormal
  have hFc : Continuous F := by unfold F; fun_prop
  have hGc : Continuous G := by unfold G; fun_prop
  have hpc : Continuous p := by unfold p; fun_prop
  have hF : cfc F K=NormedSpace.exp ((-Complex.I*(a:ℂ)) • K) := by
    unfold F
    rw [cfc_comp_const_mul _ Complex.exp K (by fun_prop) hn]
    rw [CFC.complex_exp_eq_normedSpace_exp]
  have hG : cfc G K=K*K-(c:ℂ) • 1 := by
    unfold G
    rw [cfc_sub (fun z:ℂ=>z^2) (fun _=> (c:ℂ)) K (by fun_prop) (by fun_prop),
      cfc_pow_id K 2 hn,cfc_const _ _ hn,pow_two,Algebra.algebraMap_eq_smul_one]
  have hp : cfc p K=∑ k∈Finset.range (n+1), clockCoeff a c k • (K*K-(c:ℂ) • 1)^k := by
    unfold p
    have hfun : (fun z:ℂ=>∑ k∈Finset.range (n+1), clockCoeff a c k*G z^k)=
        ∑ k∈Finset.range (n+1), (fun z:ℂ=>clockCoeff a c k*G z^k) := by ext z; simp
    rw [hfun,cfc_sum _ _ _ (fun k _=>by fun_prop)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [cfc_const_mul _ _ _ (by fun_prop),cfc_pow _ _ _ hGc.continuousOn hn,hG]
  rw [← hF,← hp,← cfc_sub F p K hFc.continuousOn hpc.continuousOn]
  apply norm_cfc_le
  · have hq : 0≤d/r := div_nonneg hd (hd.trans_lt hdr).le
    have hq1 : d/r<1 := (div_lt_one₀ (hd.trans_lt hdr)).mpr hdr
    unfold clockMajorant
    positivity
  · intro z hz
    have hh := hcollar z hz
    have hreal : z=(z.re:ℂ) := hsa.mem_spectrum_eq_re hz
    have he : F z=clockScalar a (z^2) := by
      rw [hreal,clockScalar_pos_square a _ hh.1]
    rw [he]
    exact clockTaylor_error ha hd hdr hc hh.2 n
end Operator

#print axioms operatorClockTaylor

#print axioms clockCoefficient_bound
#print axioms clockTaylor_hasSum
#print axioms clockTaylor_error
end LQG.Kinematics.HeronPhysicalBand
