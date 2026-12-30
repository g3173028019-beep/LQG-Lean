import LQG.Continuum.BoostStrandPath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! A critical scaling lemma for a genuinely twice differentiable
complex amplitude on a real field ray. No third derivative, sign,
analyticity, probability assumption or formal Taylor series is used. -/
noncomputable section
open Filter Set
open scoped Topology
namespace LQG.Continuum.BoostJet.Path
def rem2 (P:Path) (t:ℝ):ℂ:=P.val t-1-(P.a 0/2)*(t:ℂ)^2
def remv (P:Path) (t:ℝ):ℂ:=P.v t-P.a 0*(t:ℂ)
theorem rem_deriv (P:Path)(t:ℝ):HasDerivAt (rem2 P) (remv P t) t:=by
  have q:=(((hasDerivAt_id t).ofReal_comp.pow 2).const_mul (P.a 0/2))
  convert ((P.d t).sub_const 1).sub q using 1 <;> first | rfl | (simp [remv];ring)
theorem rem_peano (P:Path) (v:P.val 0=1)(d:P.v 0=0){ε:ℝ}(he:0<ε):
    ∃δ:ℝ, 0<δ ∧ ∀u:ℝ, 0≤u → u<δ → ‖rem2 P u‖≤ε*u^2:=by
  have H:∀ᶠ t:ℝ in 𝓝 0,‖remv P t‖≤ε*‖t‖:=by
    simpa [remv,d,Complex.real_smul,mul_comm] using (P.dd 0).isLittleO.bound he
  obtain ⟨δ,hd,hδ⟩:=Metric.mem_nhds_iff.mp H
  refine ⟨δ,hd,?_⟩
  intro u hp hu
  have b(x:ℝ)(hx:x∈Ico 0 u): ‖remv P x‖≤ε*u:=by
    have h:x∈Metric.ball (0:ℝ) δ:=by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hx.1] using hx.2.trans hu
    exact (hδ h).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using mul_le_mul_of_nonneg_left hx.2.le he.le)
  have h:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=u)
    (fun x _=>(rem_deriv P x).hasDerivWithinAt) b u ⟨hp,le_rfl⟩
  simpa [rem2,v,pow_two,mul_assoc] using h
def scaleTime (m:ℕ):ℝ:=1/Real.sqrt (m:ℝ)
theorem scale_limit:Tendsto scaleTime atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
theorem scale_cancel {m:ℕ}(hm:0 < m):(m:ℝ)*scaleTime m^2=1:=by
  have hp:0<(m:ℝ):=by exact_mod_cast hm
  simp [scaleTime,div_pow,Real.sq_sqrt hp.le,hp.ne']
theorem power_limit_unit (P:Path)(v:P.val 0=1)(d:P.v 0=0):
    Tendsto (fun m:ℕ=>P.val (scaleTime m)^m) atTop (𝓝 (Complex.exp (P.a 0/2))):=by
  have hl:Tendsto (fun m:ℕ=>(m:ℂ)*(P.val (scaleTime m)-1)) atTop (𝓝 (P.a 0/2)):=by
    apply Metric.tendsto_nhds.mpr;intro ε he
    obtain ⟨δ,hd,hh⟩:=rem_peano P v d (show 0<ε/2 by positivity)
    filter_upwards [eventually_gt_atTop 0,scale_limit.eventually_lt_const hd] with m hm hu
    have hp:0 ≤ scaleTime m:=by unfold scaleTime;positivity
    have C:(m:ℂ)*(scaleTime m:ℂ)^2=1:=by exact_mod_cast scale_cancel hm
    have E:(m:ℂ)*(P.val (scaleTime m)-1)-P.a 0/2=(m:ℂ)*rem2 P (scaleTime m):=by
      unfold rem2;linear_combination (P.a 0/2)*C
    rw [dist_eq_norm,E,norm_mul,Complex.norm_natCast]
    calc _ ≤ (m:ℝ)*((ε/2)*scaleTime m^2):= mul_le_mul_of_nonneg_left (hh _ hp hu) (Nat.cast_nonneg _)
         _ = ε/2:=by rw [mul_left_comm,scale_cancel hm,mul_one]
         _ < ε:=by linarith
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hl
theorem power_limit (P:Path)(v:P.val 0=1)(d:P.v 0=0)(y:ℝ):
    Tendsto (fun m:ℕ=>P.val (y/Real.sqrt m)^m) atTop (𝓝 (Complex.exp ((y:ℂ)^2*P.a 0/2))):=by
  simpa [scaled,scaleTime,div_eq_mul_inv,v,d] using power_limit_unit (P.scaled y)
    (by simp [scaled,v]) (by simp [scaled,d])
#print axioms power_limit
end LQG.Continuum.BoostJet.Path
