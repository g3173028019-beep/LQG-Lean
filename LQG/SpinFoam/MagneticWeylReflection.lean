import LQG.SpinFoam.MagneticSchatten

/-! Reciprocal chart endpoints exchange conjugate magnetic weights,
including the actual Lorentzian phase. This is an exact, finite-spin
identity for the whole integral, not only a parity assignment of labels. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section

theorem reflect_integrand (γ r:ℝ){n k:ℕ}(hk:k≤n){t:ℝ}(ht:0<t):
    (((t^2)⁻¹:ℝ):ℂ)*magIntegrand γ r n (n-k) t⁻¹=conj (magIntegrand γ r n k t):=by
  let c:=separation r;let P:=productSize c t;let s:=Real.sqrt P
  have hp:0<P:=productSize_pos (sep_nonneg r) ht.le
  have hs:0<s:=Real.sqrt_pos.mpr hp
  have eP:productSize c t⁻¹=P/t^2:=by dsimp [P,productSize];field_simp [ht.ne'] <;>ring
  have eS:Real.sqrt (productSize c t⁻¹)=s/t:=by rw [eP,Real.sqrt_div hp.le,Real.sqrt_sq ht.le]
  have L(x:ℝ):length x t⁻¹=length (-x) t/t:=by unfold length;rw [neg_neg];field_simp [ht.ne'] <;> ring
  have invlog:Real.log (length r t⁻¹/length (-r) t⁻¹)= -Real.log (length r t/length (-r) t):=by
    rw [L,L,neg_neg,div_div_div_cancel_right₀ ht.ne',←inv_div,Real.log_inv]
  have pp:conj (Complex.exp (↑(γ*(n/2)*Real.log (length r t/length (-r) t))*I))=
          Complex.exp (↑(γ*(n/2)*(-Real.log (length r t/length (-r) t)))*I):=by
    rw [←Complex.exp_conj,map_mul,conj_ofReal,Complex.conj_I];congr 1;push_cast;ring
  have N:(n-k)+k=n:=by omega
  have tc:(t:ℂ)≠0:=ofReal_ne_zero.mpr ht.ne'
  have CP:(P:ℂ)≠0:=ofReal_ne_zero.mpr hp.ne';have CS:(s:ℂ)≠0:=ofReal_ne_zero.mpr hs.ne'
  simp only [magIntegrand,weight,invlog,Nat.choose_symm hk,map_mul,map_div₀,map_pow,conj_ofReal,pp]
  change ↑((t^2)⁻¹)*((Complex.exp _/(↑(productSize c t⁻¹)*(↑(Real.sqrt (productSize c t⁻¹)):ℂ)^n))*(n.choose k:ℂ)*(↑(t⁻¹):ℂ)^(n-k))=
       (Complex.exp _/(↑P*(↑s:ℂ)^n))*(n.choose k:ℂ)*(t:ℂ)^k
  rw [eS,eP,ofReal_div,ofReal_div,ofReal_inv,ofReal_inv,ofReal_pow,div_pow,inv_pow]
  field_simp [tc,CS,CP]
  have e:(t:ℂ)^n=(t:ℂ)^k*(t:ℂ)^(n-k):=by rw [←pow_add,show k+(n-k)=n by omega]
  rw [e];ring

private theorem invert_halfline (F:ℝ→ℂ):
    (∫x in Ioi (0:ℝ),F x)=∫x in Ioi (0:ℝ),(((x^2)⁻¹:ℝ):ℂ)*F x⁻¹:=by
  rw [←integral_comp_rpow_Ioi F (p:=(-1:ℝ)) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  have h:0<x:=hx
  simp only [abs_neg,abs_one,one_mul,show (-1:ℝ)-1= -(2:ℝ) by norm_num,Real.rpow_neg h.le,Real.rpow_one,Real.rpow_two,Complex.real_smul]

theorem conjugate_magnetic_weights (γ r:ℝ){n k:ℕ}(hk:k≤n):
    magneticTransfer γ r n (n-k)=conj (magneticTransfer γ r n k):=by
  let f:=magIntegrand γ r n (n-k)
  have E: (∫x in Ioi (0:ℝ),f x)=∫x in Ioi (0:ℝ),conj (magIntegrand γ r n k x):=by
    rw [invert_halfline f];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    exact reflect_integrand γ r hk (mem_Ioi.mp hx)
  simp only [magneticTransfer,map_mul,map_add,map_natCast,map_one,←integral_conj]
  exact congrArg (((n:ℂ)+1)*·) E

#print axioms conjugate_magnetic_weights
end
end LQG.SpinFoam.Magnetic
