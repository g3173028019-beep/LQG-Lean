import LQG.Canonical.SingleLoopSpectralValues
import LQG.Canonical.SingleLoopSpinTightness
import LQG.Canonical.FormClock
/-! Zhang–Lewandowski–Li–Ma arXiv:1904.07046v2, eqs. (16), (21),
(27)–(29), all terms in the single-loop prescription and unit normalization.
Positive norm symmetrization gives A^(1/2) at the vertex; the outer
scalar-clock square root therefore generates dispersion A^(1/4).
The Euclidean-only numerical scattering history need not describe this
choice: every full-clock packet is recurrent, and its measured Wilson
spin tail is uniformly tight for all real relational times. -/
namespace LQG.Canonical.SingleLoop.Resolvent
noncomputable section
open FullForm FormGraph
attribute [local instance] kInner outInner aInner sInner
def freq(μ:ℂ):ℝ:=Real.sqrt (Real.sqrt (μ⁻¹-1).re)
def U(β t:ℝ)(x:K):K:=FormOperator.clock (data β) freq t x
theorem unitary_flow(β:ℝ):
    (∀x:K,U β 0 x=x) ∧
    (∀s t:ℝ,∀x:K,U β (s+t) x=U β s (U β t x)) ∧
    (∀t:ℝ,∀x y:K,dist (U β t x) (U β t y)=dist x y) ∧
    (∀x:K,Continuous (fun t=>U β t x)):=by
  exact ⟨FormOperator.clock_zero _ _,FormOperator.clock_add _ _,
    FormOperator.clock_dist _ _,FormOperator.clock_cont _ _⟩
theorem actual_mode(β:ℝ){μ:ℂ}(v:FormOperator.block (data β) μ)(hv:(v:K)≠0):
    (v:K)∈eig β (μ⁻¹-1) ∧ 17/638≤(μ⁻¹-1).re ∧ freq μ^4=(μ⁻¹-1).re ∧
    ∀t,U β t (v:K)=Complex.exp ((-(t*freq μ):ℝ)*Complex.I) • (v:K):=by
  have hm:μ≠0:=by rintro rfl;exact hv (FormOperator.zero_mode (data β) v)
  have e:=FormOperator.mode_eigen (data β) v hm
  have pos:=(eigenvalue_real_pos β (μ⁻¹-1) e hv).2
  have r0:0≤(μ⁻¹-1).re:=by linarith
  refine ⟨e,pos,?_,fun t=>FormOperator.clock_eigen (data β) freq t v⟩
  unfold freq;rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt r0]
theorem recurrent(β τ:ℝ)(x:K){ε:ℝ}(hε:0<ε)(M:ℕ):
    ∃n:ℕ,M≤n ∧ dist (U β (n*τ) x) x<ε:=FormOperator.clock_recurrent (data β) freq τ x hε M
theorem spin_tight(β:ℝ)(x:K){ε:ℝ}(hε:0<ε):
    ∃N:ℕ,∀t:ℝ,∑'n,‖wave (U β t x) (n+N)‖^2<ε:=by
  obtain ⟨C,hC,ht⟩:=FormOperator.clock_compact (data β) freq x
  obtain ⟨n,hn⟩:=compact_tight hC hε
  exact ⟨n,fun t=>hn _ (ht t)⟩
#print axioms unitary_flow
#print axioms actual_mode
#print axioms recurrent
#print axioms spin_tight
end
end LQG.Canonical.SingleLoop.Resolvent
