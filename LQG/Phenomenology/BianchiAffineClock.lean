import LQG.Phenomenology.BianchiCausalBounds

/-! # Two-ended affine clock of a massive or genuinely null geodesic
An upper bound K(−t) on dt/dλ at past infinity is sufficient: the
lower bound on dλ/dt still has a divergent logarithmic integral. At
future infinity the positive de Sitter scales give a constant bound. -/
namespace LQG.Phenomenology.AxisOptics
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def affineClock (e:ℝ→ℝ)(t:ℝ):ℝ:=∫r in (0:ℝ)..t,(e r)⁻¹

theorem affine_deriv {e:ℝ→ℝ}(hc:Continuous e)(hp:∀t,0<e t)(t:ℝ):
    HasDerivAt (affineClock e) ((e t)⁻¹) t:=by
  have hi:Continuous (fun r=>(e r)⁻¹):=hc.inv₀ (fun r=>(hp r).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt

theorem comparison {f F:ℝ→ℝ}{S:Set ℝ}(hS:Convex ℝ S)(df:∀t∈S,HasDerivAt f (F t) t)(hf:∀t∈S,0≤F t):
    MonotoneOn f S:=monotoneOn_of_hasDerivWithinAt_nonneg hS (fun t ht=>(df t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(df t (interior_subset ht)).hasDerivWithinAt) (fun t ht=>hf t (interior_subset ht))

theorem past_affine {e:ℝ→ℝ}{K:ℝ}(hc:Continuous e)(hp:∀t,0<e t)(hK:0<K)
   (bd:∀ᶠ t in atBot,e t≤(-t)*K):Tendsto (affineClock e) atBot atBot:=by
  obtain ⟨T,hT⟩:=eventually_atBot.mp (bd.and (eventually_lt_atBot (0:ℝ)))
  have d (t:ℝ)(ht:t≤T):HasDerivAt (fun r=>affineClock e r+log (-r)/K) ((e t)⁻¹+(1/t)/K) t:=by
    have h0:= (hT t ht).2
    have hh:=(((hasDerivAt_id t).neg.log (show -t≠0 by linarith)).div_const K)
    convert! (affine_deriv hc hp t).add hh using 1
    simp only [Pi.neg_apply,id_eq]
    field_simp [h0.ne,hK.ne',(hp t).ne'] <;> ring
  have pos (t:ℝ)(ht:t≤T):0≤(e t)⁻¹+(1/t)/K:=by
    have ⟨hh,h₀⟩:=hT t ht
    have H:=one_div_le_one_div_of_le (hp t) hh
    have hreal:1/((-t)*K)= -((1/t)/K):=by ring
    rw [hreal] at H;simp only [one_div] at H ⊢;linarith
  have hm:=comparison (convex_Iic T) d pos
  let B:=affineClock e T+log (-T)/K
  have hl:Tendsto (fun t:ℝ=> - (log (-t)/K)+B) atBot atBot:=
    (tendsto_neg_atTop_atBot.comp ((tendsto_log_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const hK)).atBot_add tendsto_const_nhds
  apply tendsto_atBot.mpr;intro c
  filter_upwards [eventually_le_atBot T,hl.eventually_le_atBot c] with t ht hb
  have h:=hm (show t∈Iic T from ht) (show T∈Iic T from mem_Iic.mpr le_rfl) ht
  change affineClock e t+log (-t)/K≤B at h;linarith

theorem future_affine {e:ℝ→ℝ}{K:ℝ}(hc:Continuous e)(hp:∀t,0<e t)(hK:0<K)
   (bd:∀ᶠ t in atTop,e t≤K):Tendsto (affineClock e) atTop atTop:=by
  obtain ⟨T,hT⟩:=eventually_atTop.mp bd
  have d (t:ℝ)(_ht:T≤t):HasDerivAt (fun r=>affineClock e r-r/K) ((e t)⁻¹-1/K) t:=
    (affine_deriv hc hp t).sub ((hasDerivAt_id t).div_const K)
  have hm:=comparison (convex_Ici T) d (fun t ht=>sub_nonneg.mpr (by simpa only [one_div] using (one_div_le_one_div_of_le (hp t) (hT t ht))))
  let B:=affineClock e T-T/K
  have hl:Tendsto (fun t:ℝ=>t/K+B) atTop atTop:=(tendsto_id.atTop_div_const hK).atTop_add tendsto_const_nhds
  apply tendsto_atTop.mpr;intro c
  filter_upwards [eventually_ge_atTop T,hl.eventually_ge_atTop c] with t ht hb
  have h:=hm (show T∈Ici T from mem_Ici.mpr le_rfl) (show t∈Ici T from ht) ht
  change B≤affineClock e t-t/K at h;linarith

theorem affine_entire {e:ℝ→ℝ}{K:ℝ}(hc:Continuous e)(hp:∀t,0<e t)(hK:0<K)
   (past:∀ᶠ t in atBot,e t≤(-t)*K)(fut:∀ᶠ t in atTop,e t≤K):
    StrictMono (affineClock e) ∧ Function.Bijective (affineClock e) ∧
    Tendsto (affineClock e) atBot atBot ∧ Tendsto (affineClock e) atTop atTop:=by
  have hmono:=strictMono_of_hasDerivAt_pos (affine_deriv hc hp) (fun t=>inv_pos.mpr (hp t))
  have hcont:=continuous_iff_continuousAt.mpr (fun t=>(affine_deriv hc hp t).continuousAt)
  have hminus:=past_affine hc hp hK past;have hplus:=future_affine hc hp hK fut
  exact ⟨hmono,⟨hmono.injective,hcont.surjective hplus hminus⟩,hminus,hplus⟩

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.affine_entire
