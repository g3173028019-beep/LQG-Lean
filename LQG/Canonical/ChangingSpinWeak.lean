import LQG.Canonical.ChangingSpinNoncompact
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! An orthogonal family of graph words with ever increasing depth is
weakly null for every fixed Hilbert-space detector. For compact detectors
its detected norm tends to zero on a subsequence. The proof uses the
actual square-summable spin-history coefficients. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
open scoped InnerProductSpace
theorem coeff_vanish(p:ℕ→Word)(hp:Function.Injective p)(y:H):
    Tendsto (fun n=>y (p n)) atTop (𝓝 0):=by
  have s:=(memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp y)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at s
  have hs:Summable (fun n=>‖y (p n)‖^2):=s.comp_injective hp
  have h:=hs.tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using h
theorem weak_words(p:ℕ→Word)(hp:Function.Injective p)(y:H):
    Tendsto (fun n=>inner ℂ (ket (p n)) y) atTop (𝓝 0):=by
  have e(n:ℕ):inner ℂ (ket (p n)) y=y (p n):=by rw [ket,lp.inner_single_left];simp
  simpa only [e] using coeff_vanish p hp y
theorem compact_small(P:H→L[ℂ]H)(hc:IsCompactOperator P)(x:ℕ→H)(M:ℝ)(hb:∀n,‖x n‖≤M)
    (weak:∀y:H,Tendsto (fun n=>inner ℂ (x n) y) atTop (𝓝 0)) {ε:ℝ}(he:0<ε):
    ∃n,‖P (x n)‖<ε:=by
  obtain ⟨C,hC,hin⟩:=hc.image_closedBall_subset_compact M
  obtain ⟨a,_,s,hs,h⟩:=hC.tendsto_subseq (x:=fun n=>P (x n)) (fun n=>hin
    ⟨x n,by rw [Metric.mem_closedBall,dist_zero_right];exact hb n,rfl⟩)
  have inn:Tendsto (fun n=>inner ℂ (P (x (s n))) a) atTop (𝓝 (inner ℂ a a)):=
    h.inner tendsto_const_nhds
  have w:=(weak (P.adjoint a)).comp hs.tendsto_atTop
  have w':Tendsto (fun n=>inner ℂ (P (x (s n))) a) atTop (𝓝 0):=by
    simpa only [Function.comp_def,ContinuousLinearMap.adjoint_inner_right] using w
  have nz:a=0:=inner_self_eq_zero.mp (tendsto_nhds_unique inn w')
  subst a
  have hn:=h.norm
  rw [norm_zero] at hn
  obtain ⟨n,hn'⟩:=(hn.eventually (eventually_lt_nhds he)).exists
  exact ⟨s n,hn'⟩
#print axioms coeff_vanish
#print axioms compact_small
end
end LQG.Canonical.ChangingSpinTree
