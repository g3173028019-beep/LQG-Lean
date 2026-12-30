import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-! Completeness upgrade needed by AL stable convergence. The tested
observables need not span the ambient nonseparable Hilbert space. If a
bounded sequence decorrelates against each of its own fixed elements,
then it tends weakly to zero even against vectors from unrelated graphs. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.StableHilbert
open Set Filter
open scoped Topology InnerProductSpace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
def tests (v:ℕ→E):Submodule ℂ E where
 carrier:={u|Tendsto (fun n=>inner ℂ u (v n)) atTop (𝓝 0)}
 zero_mem':=by simp
 add_mem':=by intro x y hx hy;change Tendsto _ _ _ at hx hy ⊢;simpa [inner_add_left] using hx.add hy
 smul_mem':=by intro z x hx;change Tendsto _ _ _ at hx ⊢;simpa [inner_smul_left] using (tendsto_const_nhds (x:=star z)).mul hx
theorem tests_closed (v:ℕ→E)(C:ℝ)(pos:0<C)(bd:∀n,‖v n‖≤C):IsClosed (tests v:Set E):=by
 apply isClosed_of_closure_subset;intro x h
 change Tendsto _ _ _
 apply Metric.tendsto_nhds.mpr;intro ε he
 obtain ⟨y,hy,near⟩:=Metric.mem_closure_iff.mp h (ε/(2*C)) (by positivity)
 have prev:Tendsto (fun n=>inner ℂ y (v n)) atTop (𝓝 0):=hy
 have close:=Metric.tendsto_nhds.mp prev (ε/2) (by positivity)
 rw [dist_eq_norm] at near
 have yn:‖x-y‖*C<ε/2:=by
   have s:‖x-y‖*(2*C)<ε:=(lt_div_iff₀ (by positivity)).mp near;nlinarith
 filter_upwards [close] with n small
 rw [dist_zero_right] at small ⊢
 calc ‖inner ℂ x (v n)‖=‖inner ℂ (x-y) (v n)+inner ℂ y (v n)‖:=by rw [inner_sub_left,sub_add_cancel]
      _≤‖inner ℂ (x-y) (v n)‖+‖inner ℂ y (v n)‖:=norm_add_le ..
      _≤‖x-y‖*C+‖inner ℂ y (v n)‖:=add_le_add_right ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (bd n) (norm_nonneg _))) _
      _<ε:=by linarith
theorem all (v:ℕ→E)(C:ℝ)(pos:0<C)(bd:∀n,‖v n‖≤C)
 (own:∀m,Tendsto (fun n=>inner ℂ (v m) (v n)) atTop (𝓝 0))(u:E):
 Tendsto (fun n=>inner ℂ u (v n)) atTop (𝓝 0):=by
 let S:=tests v
 have closed:IsClosed (S:Set E):=tests_closed _ _ pos bd
 letI:CompleteSpace S:=closed.completeSpace_coe
 have oth:Sᗮ≤S:=by
   intro b hb;change Tendsto _ _ _
   have zero (n):inner ℂ b (v n)=0:=(S.mem_orthogonal' b).mp hb (v n) (own n)
   simpa only [zero] using (tendsto_const_nhds (f:=atTop) (x:=(0:ℂ)))
 have total:S=⊤:=by
   have both:=S.isCompl_orthogonal.sup_eq_top;rwa [sup_eq_left.mpr oth] at both
 have hu:u∈S:=total ▸ Submodule.mem_top
 exact hu
#print axioms all
end LQG.Kinematics.AnalyticMesh.StableHilbert
