import LQG.Canonical.SingleLoopCompactLevel
import Mathlib.Topology.UniformSpace.Dini
/-! Uniform control of the actual measured SU(2) spin tail on every
norm-compact family of one-loop states, with no finite-energy assumption.
Dini is applied to finite sums of actual Wilson-character intensities. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Filter Topology Finset
def tailProb(N:ℕ)(x:K):ℝ:=‖x-cut N x‖^2
theorem tail_formula(N:ℕ)(x:K):tailProb N x=‖x‖^2-∑i∈range N,‖wave x i‖^2:=by
  have s:=(wave_sq x).sum_add_tsum_nat_add N
  change _+_=mass (wave x) at s;rw [mass_wave] at s
  rw [tailProb,residual];linarith only [s]
theorem tail_cont(N:ℕ):Continuous (tailProb N):=by
  simp_rw [show tailProb N=(fun x=>‖x‖^2-∑i∈range N,‖wave x i‖^2) from funext (tail_formula N)]
  fun_prop
theorem tail_anti(x:K):Antitone (fun N=>tailProb N x):=by
  intro n m h;change tailProb m x≤tailProb n x
  rw [tail_formula,tail_formula]
  apply sub_le_sub_left
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _=>sq_nonneg _)
theorem tail_zero(x:K):Tendsto (fun N=>tailProb N x) atTop (𝓝 0):=by
  simp only [tailProb,residual]
  exact tendsto_sum_nat_add (fun i=>‖wave x i‖^2)
theorem compact_tight {C:Set K}(hc:IsCompact C){ε:ℝ}(he:0<ε):
    ∃N:ℕ,∀x∈C,∑'n,‖wave x (n+N)‖^2<ε:=by
  have d:TendstoUniformlyOn tailProb (fun _=>0) atTop C:=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hc (fun n=>(tail_cont n).continuousOn)
      (fun x _=>tail_anti x) continuousOn_const (fun x _=>tail_zero x)
  obtain ⟨N,h⟩:=(Metric.tendstoUniformlyOn_iff.mp d ε he).exists
  refine ⟨N,fun x hx=>?_⟩
  have e:=h x hx;rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)] at e
  simpa only [tailProb,residual] using e
#print axioms tail_formula
#print axioms compact_tight
end
end LQG.Canonical.SingleLoop.FullForm
