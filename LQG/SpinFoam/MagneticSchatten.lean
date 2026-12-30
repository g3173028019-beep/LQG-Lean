import LQG.SpinFoam.MagneticTransfer
import LQG.SpinFoam.MagneticBeta

/-! Nuclear, rather than coherent, control of the projected Lorentz boost.
At every nonidentity fixed boost the sum of *all* minimal-K singular values
is bounded independently of spin (n≥2). It is not bounded uniformly as
the boost approaches the identity, where its exact value is n+1. -/
namespace LQG.SpinFoam.Magnetic
open Complex Finset MeasureTheory Set
noncomputable section

theorem weight_identity_cap (γ r:ℝ)(n:ℕ){t:ℝ}(ht:0≤t):
  ‖weight γ r n t‖≤1/(1+t)^(n+2):=by
  have A:=cap_simple (sep_nonneg r) ht n
  rw [←weight_cap γ r n ht,←one_div,le_div_iff₀ (by positivity)] at A
  rw [le_div_iff₀ (by positivity),pow_add,←mul_assoc];exact A

theorem choose_beta_bound (γ r:ℝ){n k:ℕ}(hk:k≤n){t:ℝ}(ht:0≤t):
  ‖magIntegrand γ r n k t‖ ≤ (n.choose k:ℝ)*betaKernel k (n-k) t:=by
  have A:=weight_identity_cap γ r n ht
  have e:k+(n-k)=n:=by omega
  rw [magIntegrand,norm_mul,norm_mul,norm_natCast,norm_pow,norm_real,Real.norm_of_nonneg ht,betaKernel,e]
  calc _ ≤ 1/(1+t)^(n+2)*(n.choose k:ℝ)*t^k :=by gcongr
       _ = _ :=by ring

theorem mag_integrable (γ r:ℝ){n k:ℕ}(hk:k≤n):
     IntegrableOn (magIntegrand γ r n k) (Ioi 0):=by
  apply ((magnetic_beta_integral k (n-k)).1.const_mul (n.choose k:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable;unfold magIntegrand weight separation length productSize;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact choose_beta_bound γ r hk (le_of_lt ht)

theorem transfer_contracts (γ r:ℝ){n k:ℕ}(hk:k≤n):‖magneticTransfer γ r n k‖≤1:=by
  have C:=norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 0)) (magIntegrand γ r n k)
  have E:=integral_mono_ae (mag_integrable γ r hk).norm ((magnetic_beta_integral k (n-k)).1.const_mul (n.choose k:ℝ)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact choose_beta_bound γ r hk (le_of_lt ht))
  have Z:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw [show (n:ℂ)+1=↑((n:ℝ)+1) by norm_cast,norm_real,Real.norm_of_nonneg (by positivity)]
  rw [magneticTransfer,norm_mul,Z]
  rw [integral_const_mul] at E
  apply (mul_le_mul_of_nonneg_left (C.trans E) (by positivity:(0:ℝ)≤n+1)).trans_eq
  rw [←mul_assoc];simpa [betaKernel,show k+(n-k)=n by omega] using radial_magnetic_norm hk

theorem trace_norm_cap (γ r:ℝ)(n:ℕ):
 (∑k ∈ range (n+1),‖magneticTransfer γ r n k‖) ≤ ((n:ℝ)+1)*(∫t in Ioi (0:ℝ),radialCap (separation r) n t):=by
  have Z:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw [show (n:ℂ)+1=↑((n:ℝ)+1) by norm_cast,norm_real,Real.norm_of_nonneg (by positivity)]
  have pt(t:ℝ)(ht:0≤t): (∑k ∈ range (n+1),‖magIntegrand γ r n k t‖)=radialCap (separation r) n t:=by
    simp only [magIntegrand,norm_mul,norm_natCast,norm_pow,norm_real,Real.norm_of_nonneg ht,mul_assoc]
    rw [←mul_sum,←weight_cap γ r n ht]
    have B: (∑k ∈ range (n+1),(n.choose k:ℝ)*t^k)=(1+t)^n:=by
      rw [add_comm (1:ℝ) t,add_pow];apply sum_congr rfl;intro k _;simp [mul_comm]
    rw [B]
  simp only [magneticTransfer,norm_mul,Z,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑k ∈ range (n+1), ∫t in Ioi (0:ℝ),‖magIntegrand γ r n k t‖:=sum_le_sum (fun k _=>norm_integral_le_integral_norm _)
    _ = _ :=by
      rw [←integral_finsetSum _ (fun k hk=>(mag_integrable γ r (by simpa [Nat.lt_succ_iff] using hk)).norm)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact pt t (le_of_lt ht)

theorem nuclear_away_identity (γ r:ℝ){n:ℕ}(hn:2≤n)(hr:0<separation r):
 (∑k ∈ range (n+1),‖magneticTransfer γ r n k‖)≤16/separation r:=by
  apply (trace_norm_cap γ r n).trans
  apply (mul_le_mul_of_nonneg_left (integrated_cap hr hn) (by positivity:(0:ℝ)≤n+1)).trans
  rw [le_div_iff₀ hr];field_simp;nlinarith

#print axioms transfer_contracts
#print axioms nuclear_away_identity
end
end LQG.SpinFoam.Magnetic
