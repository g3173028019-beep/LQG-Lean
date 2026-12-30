import LQG.Canonical.SingleLoopTailProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Compact energy sets in the complete one-loop Hilbert space after
the Lorentzian term is included BEFORE positive symmetrization.
Finite rank is used only to approximate an unrestricted-spin state;
the conclusion is about the actual norm topology. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Filter Topology Finset Set Metric
open scoped InnerProductSpace
@[fun_prop] theorem wave_cont(n:ℕ):Continuous (fun x:K=>wave x n):=by
  simp only [wave,twist,HilbertBasis.repr_apply_apply]
  exact continuous_const.mul (continuous_const.inner continuous_id)
theorem q_cont(β:ℝ)(i:ℕ):Continuous (fun x:K=>q β (wave x) i):=by
  cases i <;> simp only [q,R,realPart,imagPart,raw,transpose,applyFirst,lor] <;>fun_prop
theorem level_closed(β M E:ℝ):IsClosed (level β M E):=by
  unfold level;rw [setOf_and,setOf_forall]
  apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
  apply isClosed_iInter;intro N
  exact isClosed_le (continuous_finsetSum _ fun i _=>q_cont β i) continuous_const
theorem uniform_cut(β M E δ:ℝ)(hδ:0<δ):
    ∃N,∀x∈level β M E,‖x-cut N x‖<δ:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (2*(2*E+(9/2)*M^2)/δ^2)
  have hn:2*(2*E+(9/2)*M^2)<(N:ℝ)*δ^2:=(div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN
  have w:(N:ℝ)/2≤weight N:=by unfold weight spin;nlinarith [sq_nonneg (N:ℝ)]
  have w0:0≤weight N:=by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have l:1≤lam β^2:=by unfold lam;nlinarith [sq_nonneg β,sq_nonneg (β^2)]
  have m:(N:ℝ)/2≤lam β^2*weight N:=by nlinarith only [w,mul_nonneg (sub_nonneg.mpr l) w0]
  refine ⟨N,fun x hx=>?_⟩
  by_contra! h
  have s:δ^2≤‖x-cut N x‖^2:=(sq_le_sq₀ hδ.le (norm_nonneg _)).mpr h
  have p:=mul_le_mul m s (sq_nonneg δ) (mul_nonneg (sq_nonneg _) w0)
  linarith [level_error hx N]
def synth(N:ℕ)(z:Fin N→ℂ):K:=∑i:Fin N,z i • b i.val
theorem synth_cut(N:ℕ)(x:K):synth N (fun i=>b.repr x i.val)=cut N x:=
  Fin.sum_univ_eq_sum_range (fun i=>b.repr x i • b i) N
def box(N:ℕ)(M:ℝ):Set K:=synth N '' closedBall (0:Fin N→ℂ) M
theorem box_compact(N:ℕ)(M:ℝ):IsCompact (box N M):=by
  apply (isCompact_closedBall _ _).image
  unfold synth;fun_prop
theorem cut_in_box(N:ℕ)(x:K)(M:ℝ)(h:‖x‖≤M):cut N x∈box N M:=by
  refine ⟨fun i=>b.repr x i.val,?_,synth_cut N x⟩
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr
  intro i;rw [HilbertBasis.repr_apply_apply]
  exact (norm_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using h)
theorem compact_level(β M E:ℝ):IsCompact (level β M E):=by
  apply TotallyBounded.isCompact_of_isClosed _ (level_closed β M E)
  apply Metric.totallyBounded_iff.mpr;intro ε hε
  obtain ⟨N,hc⟩:=uniform_cut β M E (ε/2) (by linarith)
  obtain ⟨t,ht,hb⟩:=Metric.totallyBounded_iff.mp (box_compact N M).totallyBounded (ε/2) (by linarith)
  refine ⟨t,ht,?_⟩
  intro x hx
  have h:=hb (cut_in_box N x M hx.1)
  simp only [Set.mem_iUnion,Metric.mem_ball] at h ⊢
  obtain ⟨z,hz,dz⟩:=h;refine ⟨z,hz,?_⟩
  have ds:dist x (cut N x)<ε/2:=by rw [dist_eq_norm];exact hc x hx
  linarith [dist_triangle x (cut N x) z]
#print axioms uniform_cut
#print axioms compact_level
end
end LQG.Canonical.SingleLoop.FullForm
