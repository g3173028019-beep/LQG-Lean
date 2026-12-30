import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic

/-! # First asymptotic coefficient in an inverse-volume clock
Given g→0 and f'/g'→m with g' eventually nonzero, first *prove* that
f has a finite limit. Cauchy's mean value theorem gives a tail Lipschitz
bound relative to g. Only then can the 0/0 rule identify the coefficient.
In the cosmology application g=1/V and f=log(a_i/a_j); convergence of
the scale-factor shape is a conclusion, not a new boundary condition.
-/
namespace LQG.Phenomenology.VolumeClock
open Real Filter Set
open scoped Topology
noncomputable section

theorem tail_asymptote {f g F G : ℝ→ℝ} {m:ℝ}
    (hf : ∀t,HasDerivAt f (F t) t) (hg : ∀t,HasDerivAt g (G t) t)
    (hg0 : Tendsto g atTop (𝓝 0)) (hG : ∀ᶠ t in atTop,G t≠0)
    (hr : Tendsto (fun t=>F t/G t) atTop (𝓝 m)) :
    ∃L:ℝ,Tendsto f atTop (𝓝 L) ∧ Tendsto (fun t=>(f t-L)/g t) atTop (𝓝 m):=by
  let B:=|m|+1
  have hb:0<B:=by dsimp [B];positivity
  have ht:=hr.abs.eventually_lt_const (show |m|<B by dsimp [B];linarith)
  obtain ⟨T,hT⟩:=eventually_atTop.mp (hG.and ht)
  have hfc:Continuous f:=continuous_iff_continuousAt.mpr (fun t=>(hf t).continuousAt)
  have hgc:Continuous g:=continuous_iff_continuousAt.mpr (fun t=>(hg t).continuousAt)
  have hbd {s t:ℝ} (hTs:T≤s) (hst:s<t) : dist (f t) (f s)≤dist (g t) (g s)*B:=by
    obtain ⟨c,hc,he⟩:=exists_ratio_hasDerivAt_eq_ratio_slope f F hst hfc.continuousOn
      (fun r _=>hf r) g G hgc.continuousOn (fun r _=>hg r)
    have H:=hT c (hTs.trans hc.1.le)
    have he' : f t-f s=(g t-g s)*(F c/G c):=by rw [←mul_div_assoc,eq_div_iff H.1];exact he.symm
    rw [Real.dist_eq,Real.dist_eq,he',abs_mul]
    exact mul_le_mul_of_nonneg_left (H.2.le) (abs_nonneg _)
  have hC : CauchySeq f:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K,hK⟩:=Metric.cauchySeq_iff.mp hg0.cauchySeq (ε/B) (div_pos hε hb)
    use max T K
    intro s hs t ht'
    have H (u v:ℝ) (hu:max T K≤u) (hv:max T K≤v) (hvu:v<u):dist (f u) (f v)<ε:=
      (hbd ((le_max_left _ _).trans hv) hvu).trans_lt ((lt_div_iff₀ hb).mp
        (hK u ((le_max_right _ _).trans hu) v ((le_max_right _ _).trans hv)))
    rcases lt_trichotomy s t with st|eq|ts
    · rw [dist_comm];exact H t s ht' hs st
    · simpa only [eq,dist_self] using hε
    · exact H s t hs ht' ts
  obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete hC
  refine ⟨L,hL,?_⟩
  apply HasDerivAt.lhopital_zero_atTop (Eventually.of_forall (fun t=>(hf t).sub_const L))
    (Eventually.of_forall hg) hG _ hg0 hr
  simpa only [sub_self] using hL.sub_const L

end
end LQG.Phenomenology.VolumeClock

#print axioms LQG.Phenomenology.VolumeClock.tail_asymptote
