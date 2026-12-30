import LQG.Canonical.SingleLoopCoercive
/-! Quantified norm error of the actual finite-spin projection in the
one-loop SU(2) class-function Hilbert space. Closed form sublevels use
finite partial energy sums, avoiding the misleading value of a divergent
tsum outside the domain. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
abbrev K:=CharacterSpace.sector
abbrev b:=CharacterSpace.basis
def cut(N:ℕ)(x:K):K:=∑i∈range N,b.repr x i • b i
theorem cut_coeff(N i:ℕ)(x:K):inner ℂ (b i) (cut N x)=
    if i<N then b.repr x i else 0:=by
  classical
  by_cases h:i<N
  · rw [if_pos h];exact b.orthonormal.inner_right_sum _ (mem_range.mpr h)
  · rw [if_neg h,cut,inner_sum]
    apply sum_eq_zero;intro j hj;rw [inner_smul_right (b i) (b j) (b.repr x j),orthonormal_iff_ite.mp b.orthonormal,if_neg (by intro e;subst j;exact h (mem_range.mp hj)),mul_zero]
theorem mass_wave(x:K):mass (wave x)=‖x‖^2:=by
  simpa only [mass,wave,twist_norm,HilbertBasis.repr_apply_apply] using b.tsum_norm_inner_sq x
theorem residual(N:ℕ)(x:K):‖x-cut N x‖^2=∑'n,‖wave x (n+N)‖^2:=by
  let f:ℕ→ℝ:=fun i=>‖inner ℂ (b i) (x-cut N x)‖^2
  have hs:Summable f:=(b.hasSum_norm_inner_sq _).summable
  have head:∑i∈range N,f i=0:=by
    apply sum_eq_zero;intro i hi
    simp only [f,inner_sub_right,cut_coeff,if_pos (mem_range.mp hi),HilbertBasis.repr_apply_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have tail(n:ℕ):f (n+N)=‖wave x (n+N)‖^2:=by
    simp only [f,inner_sub_right,cut_coeff,if_neg (by omega : ¬ n+N<N),sub_zero,wave,twist_norm,HilbertBasis.repr_apply_apply]
  have d:=hs.sum_add_tsum_nat_add N
  rw [head,zero_add] at d
  calc
    _=∑'i,f i:=(b.tsum_norm_inner_sq _).symm
    _=∑'n,f (n+N):=d.symm
    _=_:=tsum_congr tail
def level(β M E:ℝ):Set K:={x|‖x‖≤M ∧ ∀N,∑i∈range N,q β (wave x) i≤E}
theorem level_spec {β M E:ℝ}{x:K}(h:x∈level β M E):Summable (q β (wave x)) ∧ energy β (wave x)≤E:=by
  have hs:=summable_of_sum_range_le (fun n=>show 0≤q β (wave x) n by unfold q;positivity) h.2
  exact ⟨hs,hs.tsum_le_of_sum_range_le h.2⟩
theorem level_error {β M E:ℝ}{x:K}(h:x∈level β M E)(N:ℕ):
    lam β^2*weight N*‖x-cut N x‖^2≤2*E+(9/2)*M^2:=by
  obtain ⟨hs,he⟩:=level_spec h
  have d:=high_spin_tail β (wave_sq x) hs N
  rw [←residual,mass_wave] at d
  have m:= (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.1)).mpr h.1
  linarith
#print axioms residual
#print axioms level_error
end
end LQG.Canonical.SingleLoop.FullForm
