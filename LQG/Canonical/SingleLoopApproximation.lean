import LQG.Canonical.SingleLoopFormUpper
import LQG.Canonical.SingleLoopFormEmbedding
/-! The closed maximal first-order form is exactly the closure of
its finite Wilson-character restriction: truncating a physical state
converges in the complete form norm, not merely the kinematical norm. -/
namespace LQG.Canonical.SingleLoop.FormGraph
noncomputable section
open FullForm Filter Topology Finset LQG.Kinematics
theorem wave_res(N i:ℕ)(x:K):wave (x-cut N x) i=if i<N then 0 else wave x i:=by
  simp only [wave,twist,HilbertBasis.repr_apply_apply,inner_sub_right]
  rw [cut_coeff];by_cases h:i<N <;>simp only [h,if_true,if_false,HilbertBasis.repr_apply_apply,sub_self,sub_zero,mul_zero]
theorem weighted_tail(N:ℕ)(x:K)(h:sqsum (lor (wave x))):
    mass (lor (wave (x-cut N x)))=∑'n,‖lor (wave x) (n+N)‖^2:=by
  let f:ℕ→ℝ:=fun i=>‖lor (wave (x-cut N x)) i‖^2
  have zero:∀i<N,f i=0:=by
    intro i hi;simp only [f,lor,wave_res,if_pos hi,mul_zero,norm_zero,zero_pow (by decide : 2≠0)]
  have tail(n:ℕ):f (n+N)=‖lor (wave x) (n+N)‖^2:=by
    simp only [f,lor,wave_res,if_neg (by omega : ¬n+N<N)]
  have hs:Summable f:=by
    apply (summable_nat_add_iff N).mp
    simpa only [tail] using (summable_nat_add_iff (f:=fun n=>‖lor (wave x) n‖^2) N).mpr h
  have e:=hs.sum_add_tsum_nat_add N
  rw [sum_eq_zero (fun i hi=>zero i (mem_range.mp hi)),zero_add] at e
  exact e.symm.trans (tsum_congr tail)
def mode(β:ℝ)(n:ℕ):space β:=Classical.choose (exists_of_finite β (b n) ((actual_domain β _).mpr (Diagonal.mode_mem b L n)))
theorem mode_val(β:ℝ)(n:ℕ):incl β (mode β n)=b n:=Classical.choose_spec (exists_of_finite β (b n) ((actual_domain β _).mpr (Diagonal.mode_mem b L n)))
def trunc(β:ℝ)(z:space β)(N:ℕ):space β:=∑i∈range N,b.repr (incl β z) i •mode β i
theorem trunc_val(β:ℝ)(z:space β)(N:ℕ):incl β (trunc β z N)=cut N (incl β z):=by
  simp only [trunc,map_sum,map_smul,mode_val,cut]
theorem graph_norm_control (β:ℝ)(z:space β)(N:ℕ):
    ‖z-trunc β z N‖^2≤(11/2)*(∑'n,‖wave (incl β z) (n+N)‖^2)
      +(2*lam β^2+36)*(∑'n,‖lor (wave (incl β z)) (n+N)‖^2):=by
  let x:=incl β z
  have h:=(sq_iff_lor β (wave_sq x)).mp (summable_of_graph β z)
  have diff:=norm_eq β (z-trunc β z N)
  have hd:=(sq_iff_lor β (wave_sq _)).mp (summable_of_graph β (z-trunc β z N))
  have u:=upper β (wave_sq _) hd
  rw [map_sub,trunc_val] at diff u
  rw [mass_wave,weighted_tail N x h] at u
  rw [←FullForm.residual N (incl β z)];dsimp only [x] at u;linarith only [diff,u]
theorem trunc_converges(β:ℝ)(z:space β):Tendsto (trunc β z) atTop (𝓝 z):=by
  let x:=incl β z
  have a:=tendsto_sum_nat_add (fun i=>‖wave x i‖^2)
  have c:=tendsto_sum_nat_add (fun i=>‖lor (wave x) i‖^2)
  have both: Tendsto (fun N=>(11/2)*(∑'n,‖wave x (n+N)‖^2)+(2*lam β^2+36)*(∑'n,‖lor (wave x) (n+N)‖^2)) atTop (𝓝 0):=by
    simpa using (a.const_mul (11/2)).add (c.const_mul (2*lam β^2+36))
  have lim:=squeeze_zero (fun N=>sq_nonneg ‖z-trunc β z N‖) (graph_norm_control β z) both
  rw [tendsto_iff_dist_tendsto_zero]
  have w:=lim.sqrt
  convert w using 1
  · funext N;rw [dist_eq_norm'];exact (Real.sqrt_sq (norm_nonneg (z-trunc β z N))).symm
  · rw [Real.sqrt_zero]
theorem form_core(β:ℝ):(Submodule.span ℂ (Set.range (mode β))).topologicalClosure=⊤:=by
  apply top_unique;intro z _
  apply mem_closure_of_tendsto (trunc_converges β z)
  apply Eventually.of_forall;intro N
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
#print axioms graph_norm_control
#print axioms trunc_converges
#print axioms form_core
end
end LQG.Canonical.SingleLoop.FormGraph
