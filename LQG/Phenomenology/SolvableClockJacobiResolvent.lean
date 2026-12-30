import LQG.Phenomenology.SolvableClockJacobiRange

/-! # Physical resolvent of the dimensionless sLQC constraint at −1
Multiplication by 1/(1+k²) is bounded, injective and symmetric. On the actual
volume stencil it inverts (1+Θ) one finite column at a time; this is used to
recover the unbounded maximal graph without assuming an extension at infinity. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
noncomputable section

def rValue (k:ℝ):ℂ:=(((1+k^2)⁻¹:ℝ):ℂ)
private theorem rMem:MemLp rValue ⊤ physicalMeasure:=by
  apply memLp_top_of_bound (C:=1)
  · apply Continuous.aestronglyMeasurable
    exact Complex.continuous_ofReal.comp ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun k=>by change (1+k^2:ℝ)≠0;positivity))
  · apply Eventually.of_forall;intro k
    simp only [rValue,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<1+k^2)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg k])
private def rKet:Lp ℂ ⊤ physicalMeasure:=rMem.toLp _

def jacobiResolvent:Spe→L[ℂ]Spe:=(ContinuousLinearMap.mul ℂ ℂ).holderL physicalMeasure ⊤ 2 2 rKet

theorem resolvent_ae (f:Spe):(jacobiResolvent f:ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>rValue k*f k:=by
  have H:=(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) rKet f
  filter_upwards [H,rMem.coeFn_toLp] with k hk hm
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 rKet f) k=_
  rw [hk];change rKet k*f k=_;rw [show rKet k=rValue k from hm]

theorem resolvent_injective:Function.Injective jacobiResolvent:=by
  intro f g E;apply Lp.ext
  filter_upwards [resolvent_ae f,resolvent_ae g] with k hf hg
  have e:=congrArg (fun v:Spe=>v k) E
  change jacobiResolvent f k=jacobiResolvent g k at e
  rw [show jacobiResolvent f k=rValue k*f k from hf,show jacobiResolvent g k=rValue k*g k from hg] at e
  exact mul_left_cancel₀ (by unfold rValue;exact_mod_cast inv_ne_zero (by positivity : (1+k^2)≠0)) e

theorem resolvent_form(f g:Spe):inner ℂ (jacobiResolvent f) g=inner ℂ f (jacobiResolvent g):=by
  rw [L2.inner_def,L2.inner_def];apply integral_congr_ae
  filter_upwards [resolvent_ae f,resolvent_ae g] with k hf hg
  simp only [RCLike.inner_apply,hf,hg,map_mul,rValue,Complex.conj_ofReal];ring

theorem resolvent_column(j:ℕ):jacobiResolvent (shiftedColumn j)=eigenmode j:=by
  apply Lp.ext;filter_upwards [resolvent_ae (shiftedColumn j),shifted_coordinates j,(mode_mem j).coeFn_toLp] with k h1 h2 h3
  change jacobiResolvent (shiftedColumn j) k=eigenmode j k
  rw [show jacobiResolvent (shiftedColumn j) k=rValue k*shiftedColumn j k from h1,show shiftedColumn j k=(1+(k:ℂ)^2)*Dirichlet.mode (k:ℂ) j from h2,show eigenmode j k=Quadrature.modal (statePoly j) k from h3,←modal_at,←mul_assoc]
  unfold rValue;push_cast
  rw [inv_mul_cancel₀,one_mul]
  exact_mod_cast (by positivity : (1+k^2)≠0)

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.resolvent_form
#print axioms LQG.Phenomenology.ClockReturn.Spectral.resolvent_column
