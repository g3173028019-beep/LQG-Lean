import LQG.SpinFoam.ReflectedTraceSum
import LQG.SpinFoam.MagneticEdgeAsymptotic
import LQG.SpinFoam.PolarBandTruncation

/-! Exact large-j limit of every positive integer Schatten power of the
minimal spin-j boost compression at a fixed nonzero relative rapidity.
The finite paired magnetic trace is folded at its Weyl midpoint before
passing to the limit; its geometric tail bound is uniform in the dimension. -/
namespace LQG.SpinFoam.Magnetic
open Complex Finset MeasureTheory Filter Set Laplace
open scoped Topology
noncomputable section

theorem ratio_norm_sq (γ R:ℝ):
    ‖poleRatio γ R‖^2=1/(1+(1+γ^2)*Real.sinh R^2):=by
  have D:‖(↑(Real.cosh R):ℂ)+(γ:ℂ)*↑(Real.sinh R)*I‖^2=1+(1+γ^2)*Real.sinh R^2:=by
    rw [←normSq_eq_norm_sq];simp only [normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      I_re,I_im,mul_zero,zero_mul,mul_one,one_mul,zero_sub,sub_zero,zero_add,add_zero]
    nlinarith [Real.cosh_sq_sub_sinh_sq R]
  rw [poleRatio,norm_inv,inv_pow,D,one_div]

theorem ratio_lt_one (γ:ℝ){r:ℝ}(hr:0 < separation r):‖poleRatio γ (2*r)‖ < 1:=by
  have R:2*r≠0:=by intro h;rw [separation,h,Real.cosh_zero,sub_self,mul_zero] at hr;exact lt_irrefl _ hr
  have s:Real.sinh (2*r)≠0:=by simpa using R
  have D:1 < 1+(1+γ^2)*Real.sinh (2*r)^2:=lt_add_of_pos_right _ (mul_pos (by positivity) (sq_pos_of_ne_zero s))
  have h:=one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) D
  rw [one_div_one,←ratio_norm_sq] at h;nlinarith [norm_nonneg (poleRatio γ (2*r))]

theorem transfer_norm_profile (γ r:ℝ)(k:ℕ):
    Tendsto (fun n:ℕ=>‖magneticTransfer γ r n k‖) atTop (𝓝 (‖poleRatio γ (2*r)‖^(k+1))):=by
  have T:= (pole_profile γ r k).norm
  simpa only [norm_mul,norm_inv,Laplace.oscillation,norm_exp_ofReal_mul_I,inv_one,one_mul,norm_pow] using T

theorem schatten_power_limit (γ r:ℝ)(hr:0 < separation r){m:ℕ}(hm:1 ≤ m):
    Tendsto (fun n:ℕ=>∑k∈range (n+1),‖magneticTransfer γ r n k‖^m) atTop
      (𝓝 (2*‖poleRatio γ (2*r)‖^m/(1-‖poleRatio γ (2*r)‖^m))):=by
  let q:= (poleScale (separation r))⁻¹;let ρ:=‖poleRatio γ (2*r)‖
  have q0:0 ≤ q:=inv_nonneg.mpr (le_trans zero_le_one (poleScale_ge hr.le))
  have q1:q < 1:=inv_lt_one_of_one_lt₀ (poleScale_gt hr)
  have t0:0 ≤ ρ:=norm_nonneg _
  have t1:ρ^m < 1:=pow_lt_one₀ t0 (ratio_lt_one γ hr) (by omega)
  let A(n k:ℕ):ℝ:=‖magneticTransfer γ r n k‖^m
  have symmW(n k:ℕ)(hk:k ≤ n):A n (n-k)=A n k:=by simp [A,conjugate_magnetic_weights γ r hk]
  let W(n k:ℕ):=foldedTerm n k (A n)
  have lim(k:ℕ):Tendsto (fun n=>W n k) atTop (𝓝 (2*(ρ^m)^(k+1))):=by
    have H:=((transfer_norm_profile γ r k).pow m).const_mul (2:ℝ)
    rw [pow_right_comm] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (2*k)] with n hn
    change 2*A n k=(if 2*k ≤ n then A n k else 0)+(if 2*k < n then A n k else 0)
    rw [if_pos hn,if_pos hn.le,two_mul]
  have dom:∀ᶠ n in atTop,∀k,‖W n k‖ ≤ (4*q)*q^k:=by
    apply Eventually.of_forall;intro n k
    by_cases h:2*k ≤ n
    · have adm:k ≤ n:=by omega
      have v:0 ≤ A n k:=pow_nonneg (norm_nonneg _) _
      have B:A n k ≤ ‖magneticTransfer γ r n k‖:=by simpa [A] using pow_le_pow_of_le_one (norm_nonneg _) (transfer_contracts γ r adm) hm
      have u: q^(n-k+1) ≤ q^(k+1):=pow_le_pow_of_le_one q0 q1.le (by omega)
      have hbound:=transfer_polar_bound γ r adm
      change ‖magneticTransfer γ r n k‖ ≤ q^(k+1)+q^(n-k+1) at hbound
      have b:A n k ≤ 2*q^(k+1):=by linarith
      rw [pow_succ'] at b
      by_cases h':2*k < n <;> simp only [W,foldedTerm,h,h',↓reduceIte,add_zero]
      · rw [Real.norm_of_nonneg (add_nonneg v v),←two_mul];nlinarith
      · rw [Real.norm_of_nonneg v];nlinarith [pow_nonneg q0 k,mul_nonneg q0 (pow_nonneg q0 k)]
    · simp [W,foldedTerm,h,show ¬2*k < n by omega];positivity
  have H:=tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one q0 q1).mul_left (4*q)) lim dom
  have Hsum:(∑'k:ℕ,2*(ρ^m)^(k+1))=2*ρ^m/(1-ρ^m):=by
    simp_rw [pow_succ',←mul_assoc,tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg t0 _) t1,div_eq_mul_inv]
  rw [Hsum] at H
  exact H.congr (fun n=>folded_trace n (A n) (symmW n))

#print axioms schatten_power_limit
end
end LQG.SpinFoam.Magnetic
