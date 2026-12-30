import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Cauchy's mean-value rule at the incoming unbounded clock
For g(t)→+∞ as t→−∞, a limit of f'(t)/g'(t) yields the limit f(t)/g(t);
f itself need not be unbounded. This includes zero Kasner exponents and
avoids choosing different time origins for different axes.
-/
namespace LQG.Phenomenology.VolumeClock
open Real Set Filter
open scoped Topology
noncomputable section

theorem diverging_past {f g F G:ℝ→ℝ} {m:ℝ}
    (hf:∀t,HasDerivAt f (F t) t) (hg:∀ᶠ t in atBot,HasDerivAt g (G t) t)
    (hG:∀ᶠ t in atBot,G t≠0) (hgInf:Tendsto g atBot atTop)
    (hr:Tendsto (fun t=>F t/G t) atBot (𝓝 m)):
    Tendsto (fun t=>f t/g t) atBot (𝓝 m):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,hT⟩:=eventually_atBot.mp ((hg.and hG).and (Metric.tendsto_nhds.mp hr (ε/4) (by positivity)))
  let d:=f T-m*g T
  have h₁:∀ᶠ t in atBot,|g T/g t|<1:=by
    simpa only [abs_zero] using (hgInf.const_div_atTop (g T)).abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1)
  have h₂:∀ᶠ t in atBot,|d/g t|<ε/2:=by
    exact (hgInf.const_div_atTop d).abs.eventually_lt_const (by rw [abs_zero];positivity)
  filter_upwards [eventually_lt_atBot T,hgInf.eventually_gt_atTop 0,h₁,h₂] with t ht hgt h1 h2
  have hc:ContinuousOn g (Icc t T):=fun r hr=>(hT r hr.2).1.1.continuousAt.continuousWithinAt
  have hfc:Continuous f:=continuous_iff_continuousAt.mpr (fun r=>(hf r).continuousAt)
  obtain ⟨r,hr',hrel⟩:=exists_ratio_hasDerivAt_eq_ratio_slope f F ht hfc.continuousOn (fun r _=>hf r)
    g G hc (fun r h=>(hT r h.2.le).1.1)
  have hh:=hT r hr'.2.le
  have hrel': f t/g t-m=d/g t+(1-g T/g t)*(F r/G r-m):=by
    dsimp only [d];field_simp [hgt.ne',hh.1.2];linear_combination hrel
  have hb: |1-g T/g t|≤2:=by have hv:=abs_sub (1:ℝ) (g T/g t);rw [abs_one] at hv;linarith
  change |f t/g t-m|<ε
  rw [hrel']
  have hm:|F r/G r-m|<ε/4:=hh.2
  have hh':=mul_le_mul hb hm.le (abs_nonneg _) (show (0:ℝ)≤2 by norm_num)
  calc
    _≤|d/g t|+|1-g T/g t| * |F r/G r-m|:=by simpa only [abs_mul] using abs_add_le (d/g t) ((1-g T/g t)*(F r/G r-m))
    _<ε:=by linarith

end
end LQG.Phenomenology.VolumeClock

#print axioms LQG.Phenomenology.VolumeClock.diverging_past
