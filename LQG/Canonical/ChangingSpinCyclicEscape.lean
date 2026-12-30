import LQG.Canonical.ChangingSpinRelationalDecay
import Mathlib.MeasureTheory.Function.L2Space
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform InnerProductSpace
abbrev Cyc (ν:Measure ℝ):=Lp ℂ 2 ν
theorem wave_mem(ν:Measure ℝ)(t:ℝ)(u:Cyc ν):MemLp (fun x=>phase t x*u x) 2 ν:=by
  apply (Lp.memLp u).of_le ((phase_cont t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun x=>by simp [phase,norm_mul]
def wave(ν:Measure ℝ)(t:ℝ)(u:Cyc ν):Cyc ν:=(wave_mem ν t u).toLp _
theorem wave_ae(ν:Measure ℝ)(t:ℝ)(u:Cyc ν): ↑(wave ν t u)=ᵐ[ν] fun x=>phase t x*u x:=(wave_mem ν t u).coeFn_toLp
theorem wave_norm(ν:Measure ℝ)(t:ℝ)(u:Cyc ν):‖wave ν t u‖=‖u‖:=by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [wave_ae ν t u] with x e
  rw [e];simp [phase,norm_mul]
theorem weighted_decay(ν:Measure ℝ)[IsFiniteMeasure ν](h:ν≪volume)(F:ℝ→ℂ):
    Tendsto (fun t:ℝ=>∫x,phase t x*F x ∂ν) (cocompact ℝ) (𝓝 0):=by
  let f:ℝ→ℂ:=fun x=>((ν.rnDeriv volume x).toReal:ℂ)*F x
  have eq:(fun t:ℝ=>∫x,phase t x*F x ∂ν)=fun t:ℝ=>∫x:ℝ,𝐞 (-(x*t)) • f x:=by
    funext t
    rw [←integral_rnDeriv_smul (f:=fun x=>phase t x*F x) h]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by simp only [phase,f,Circle.smul_def,smul_eq_mul,Complex.real_smul];ring
  rw [eq];exact Real.tendsto_integral_exp_smul_cocompact f
theorem weak_escape(ν:Measure ℝ)[IsFiniteMeasure ν](h:ν≪volume)(v u:Cyc ν):
    Tendsto (fun t=>inner ℂ v (wave ν t u)) (cocompact ℝ) (𝓝 0):=by
  have eq(t:ℝ):inner ℂ v (wave ν t u)=∫x,phase t x*inner ℂ (v x) (u x) ∂ν:=by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [wave_ae ν t u] with x e
    change inner ℂ (v x) (wave ν t u x)=_
    rw [e,RCLike.inner_apply,RCLike.inner_apply];ring
  simpa only [eq] using weighted_decay ν h (fun x=>inner ℂ (v x) (u x))
/-- A finite list of graph words is a finite physical Born detector in the original history Hilbert space. -/
theorem finite_graph_escape(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](h:Stieltjes g μ)
    (J:Cyc (clockMeasure μ)→L[ℂ]H)(u:Cyc (clockMeasure μ))(s:Finset Word):
    Tendsto (fun t=>∑ p ∈ s,‖J (wave (clockMeasure μ) t u) p‖^2) (cocompact ℝ) (𝓝 0):=by
  haveI : IsFiniteMeasure (clockMeasure μ):=by unfold clockMeasure;infer_instance
  have ac:=frequency_ac (bare_ac g μ h)
  have lim(p:Word):Tendsto (fun t=>‖J (wave (clockMeasure μ) t u) p‖^2) (cocompact ℝ) (𝓝 0):=by
    have l:=weak_escape (clockMeasure μ) ac (J.adjoint (ket p)) u
    simp only [ContinuousLinearMap.adjoint_inner_left,ket_eval] at l
    simpa only [norm_zero,zero_pow (by decide:2≠0)] using l.norm.pow 2
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun p _=>lim p)
#print axioms wave_norm
#print axioms weak_escape
#print axioms finite_graph_escape
end
end LQG.Canonical.ChangingSpinTree
