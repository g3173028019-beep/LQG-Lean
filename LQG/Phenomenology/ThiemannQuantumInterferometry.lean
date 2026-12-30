import LQG.Phenomenology.ThiemannQuantumPackets

/-! # A projective measurement of extension dependence
A normalizable momentum profile, however narrow, is not a single
momentum eigenmode. For a nonconstant extension its reflected and
constant-phase rays are strictly distinguishable. Yet for packets
supported on k≥K the actual complement-projection Born probability is
at most 4 exp(-2πK). These tests concern the outer-x asymptotic channels
of the reduced model, not an observed cosmological bound. -/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Filter Set Complex
open scoped ComplexConjugate
noncomputable section

theorem no_scalar_multiple (b:ℝ)(h:(highPhase b)^2≠1)(f:Packet)(hf:f≠0)(c:ℂ):
    reflected b f≠c • f:=by
  intro e
  let S:Set ℝ:={k | 0<k ∧ multiplier b k=c}
  have s:S.Subsingleton:=by
    intro x hx y hy
    exact multiplier_injective b h hx.1 hy.1 (hx.2.trans hy.2.symm)
  have p:=reflected_ae b f;rw [e] at p
  apply hf;apply Lp.ext
  filter_upwards [p,Lp.coeFn_smul c f,ae_restrict_mem (μ:=volume) measurableSet_Ioi,s.countable.ae_notMem momMeasure,Lp.coeFn_zero ℂ 2 momMeasure] with k a hsm hk hout hz
  rw [hsm,Pi.smul_apply,smul_eq_mul] at a
  rw [hz];change f k=0
  exact (mul_eq_zero.mp (show (multiplier b k-c)*f k=0 by rw [sub_mul,←a,sub_self])).resolve_left (sub_ne_zero.mpr (fun hh=>hout ⟨hk,hh⟩))

theorem coherent_miss_strict (b:ℝ)(h:(highPhase b)^2≠1)(f:Packet)(hf:‖f‖=1):
    0<1-‖Inner.inner ℂ f (reflected b f)‖^2:=by
  have h1:‖reflected b f‖=1:=(packet_norm b f).trans hf
  have nf:f≠0:=by intro z;rw [z,norm_zero] at hf;norm_num at hf
  have nx:reflected b f≠0:=by intro z;rw [z,norm_zero] at h1;norm_num at h1
  have le:=norm_inner_le_norm f (reflected b f) (𝕜:=ℂ)
  have lt:‖Inner.inner ℂ f (reflected b f)‖<‖f‖*‖reflected b f‖:=lt_of_le_of_ne le (by
    intro he;obtain ⟨c,_,e⟩:=(norm_inner_eq_norm_iff nf nx).mp he;exact no_scalar_multiple b h f nf c e)
  rw [hf,h1,one_mul] at lt
  nlinarith [mul_pos (sub_pos.mpr lt) (show 0<1+‖Inner.inner ℂ f (reflected b f)‖ by positivity)]

theorem coherent_miss_bound {K:ℝ}(b:ℝ)(f:Packet)(hf:‖f‖=1)
    (hs:∀ᵐ k ∂momMeasure,k<K→f k=0):1-‖Inner.inner ℂ f (reflected b f)‖^2≤4*(qMode K)^2:=by
  let x:=reflected b f;let y:=highPhase b • f
  have nx:‖x‖=1:=(packet_norm b f).trans hf
  have ny:‖y‖=1:=by rw [show y=highPhase b • f by rfl,norm_smul,hp_unit,hf,one_mul]
  have nb:‖x-y‖≤2*qMode K:=by simpa only [hf,mul_one] using high_pass b f hs
  have sq:=pow_le_pow_left₀ (norm_nonneg (x-y)) nb 2
  rw [norm_sub_sq (𝕜:=ℂ),nx,ny] at sq
  have eq:‖Inner.inner ℂ x y‖=‖Inner.inner ℂ f x‖:=by rw [show y=highPhase b • f by rfl,inner_smul_right,norm_mul,hp_unit,one_mul,norm_inner_symm]
  have re:=Complex.re_le_norm (Inner.inner ℂ x y);rw [eq] at re
  change (1:ℝ)^2-2*(Inner.inner ℂ x y).re+1^2≤(2*qMode K)^2 at sq
  change 1-‖Inner.inner ℂ f x‖^2≤_
  nlinarith [sq_nonneg (1-‖Inner.inner ℂ f x‖)]

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.coherent_miss_strict
#print axioms LQG.Phenomenology.ThiemannQuantum.coherent_miss_bound
