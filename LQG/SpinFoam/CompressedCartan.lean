import LQG.SpinFoam.MagneticSchatten

/-! Diagonal compressed boost operator in normalized magnetic coordinates.
The connected coherent matrix coefficient is exactly reconstructed; for
zero rapidity every magnetic eigenvalue is one. A norm bound valid only
for coherent rays must not be mistaken for a trace-class estimate. -/
namespace LQG.SpinFoam.Magnetic
open Complex Finset MeasureTheory Set Matrix
open scoped ComplexConjugate
noncomputable section

abbrev MagIx(n:ℕ):=Fin (n+1)
def coherentColumn (n:ℕ)(ξ:Spinor)(k:MagIx n):ℂ:=
  (Real.sqrt (n.choose k):ℝ)*ξ.1^(n-k.val)*ξ.2^k.val
def boostMatrix (γ r:ℝ)(n:ℕ):Matrix (MagIx n) (MagIx n) ℂ:=diagonal (fun k=>magneticTransfer γ r n k)

theorem col_product (n:ℕ)(ξ χ:Spinor)(k:MagIx n):
  conj (coherentColumn n χ k)*coherentColumn n ξ k=polarMonomial n k ξ χ:=by
  have H:(Real.sqrt (n.choose k):ℝ)*(Real.sqrt (n.choose k))=(n.choose k):=Real.mul_self_sqrt (by positivity)
  have C:((Real.sqrt (n.choose k):ℝ):ℂ)*((Real.sqrt (n.choose k):ℝ):ℂ)=(n.choose k:ℂ):=by exact_mod_cast H
  simp only [coherentColumn,polarMonomial,map_mul,map_pow,conj_ofReal,mul_pow]
  linear_combination (ξ.1^(n-k.val)*ξ.2^k.val*conj χ.1^(n-k.val)*conj χ.2^k.val)*C

theorem monomial_reproduction (n:ℕ)(ξ χ:Spinor):
    (∑k:MagIx n,conj (coherentColumn n χ k)*coherentColumn n ξ k)=herm χ ξ^n:=by
  simp_rw [col_product,polarMonomial]
  rw [Fin.sum_univ_eq_sum_range (fun k=>(n.choose k:ℂ)*(ξ.1*conj χ.1)^(n-k)*(ξ.2*conj χ.2)^k)]
  unfold herm;rw [add_comm (conj χ.1*ξ.1) (conj χ.2*ξ.2),add_pow];apply sum_congr rfl;intro k _;simp only [mul_pow];ring

theorem magnetic_identity (γ:ℝ){n k:ℕ}(hk:k≤n):magneticTransfer γ 0 n k=1:=by
  have e(t:ℝ)(ht:0≤t):magIntegrand γ 0 n k t=((n.choose k:ℝ)*(t^k/(1+t)^(n+2)):ℝ):=by
    have h:0<1+t:=by positivity
    simp only [magIntegrand,weight,length,neg_zero,Real.exp_zero,one_mul,div_self h.ne',Real.log_one,
      mul_zero,ofReal_zero,zero_mul,exp_zero,separation,Real.cosh_zero,sub_self,productSize,zero_add,add_zero,
      Real.sqrt_sq h.le,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_pow,ofReal_add,ofReal_one,pow_add]
    ring
  rw [magneticTransfer,integral_congr_ae (Filter.Eventually.mono (ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi) (fun t ht=>e t (le_of_lt ht))),
    integral_complex_ofReal,integral_const_mul,←ofReal_natCast n,←ofReal_one,←ofReal_add,←ofReal_mul]
  apply congrArg ofReal
  rw [←mul_assoc];exact radial_magnetic_norm hk

theorem boostMatrix_zero (γ:ℝ)(n:ℕ):boostMatrix γ 0 n=1:=by
  ext i j;by_cases e:i=j
  · subst j;simp [boostMatrix,magnetic_identity γ (Nat.lt_succ_iff.mp i.isLt)]
  · simp [boostMatrix,Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]

theorem matrix_generates (γ r:ℝ)(n:ℕ)(ξ η:Spinor):
  ((n:ℂ)+1)*(∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z)=
    (Real.pi:ℂ)*∑k:MagIx n,conj (coherentColumn n (antipode η) k)*((boostMatrix γ r n)*ᵥ(coherentColumn n ξ)) k:=by
  rw [magnetic_reconstruction];congr 1
  rw [←Fin.sum_univ_eq_sum_range (fun k=>polarMonomial n k ξ (antipode η)*magneticTransfer γ r n k)]
  apply sum_congr rfl;intro k _
  rw [boostMatrix,Matrix.mulVec_diagonal,←col_product n ξ (antipode η) k];ring

theorem nuclear_identity_contrast (γ:ℝ)(n:ℕ):
 (∑k:MagIx n,‖boostMatrix γ 0 n k k‖)=(n:ℝ)+1:=by simp [boostMatrix_zero]
#print axioms matrix_generates
#print axioms boostMatrix_zero
#print axioms nuclear_identity_contrast
end
end LQG.SpinFoam.Magnetic
