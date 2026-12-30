import LQG.Phenomenology.RotatingHorizonResolvedLower

/-! # Does the rotating entropy discrepancy survive a real area measurement?
Within the marked external-representation ensemble, yes: at *every positive
fixed resolution* W, c=o(A) retains the stationary leading entropy; counting
all integrable c≥vA gives an exponentially small fraction relative to the
actual stationary count in the same interval. No continuation of γ or use
of the modular/Casimir rotating boundary conditions is made here. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter Finset
open scoped Topology
noncomputable section

theorem resolved_subextensive {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k c:ι→ℕ}{u β W:ℝ}
    (hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hW:0<W)
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop)(hc:∀ᶠ i in l,c i≤k i)
    (hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 0)):
    Tendsto (fun i=>log (shellCount (k i) u hu (A i) W (c i))/A i) l (𝓝 β):=by
  have ⟨P,R⟩:=resolved_marked_lower hu hb hr hW hA hk hc hv (by simp)
  apply tendsto_order.mpr;constructor
  · simpa using R
  · intro t ht;have H:=(subextensive_entropy_rate hA hk hc hv hu hb hr).eventually_lt_const ht
    filter_upwards [H,P,hA.eventually_gt_atTop 0] with i hi p ha
    exact (div_le_div_of_nonneg_right (log_le_log p (shell_le_cumulative _ hu _ _ _)) ha.le).trans_lt hi

def macroWindow(k:ℕ)(u:ℝ)(hu:0<u)(v A W:ℝ):ℝ:=
  ∑c∈range (k+1),if v*A≤(c:ℝ) then shellCount k u hu A W c else 0

theorem macrowindow_le(k:ℕ){u:ℝ}(hu:0<u)(v A W:ℝ):
    macroWindow k u hu v A W≤macroCount k u hu v A:=by
  unfold macroWindow macroCount;push_cast;apply sum_le_sum;intro c _;split_ifs
  · exact shell_le_cumulative _ hu _ _ _
  · exact le_rfl

theorem resolved_relative_penalty {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}{u β v W:ℝ}
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop)(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hv:0<v)(hW:0<W):
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀ᶠ i in l,
      macroWindow (k i) u hu v (A i) W / shellCount (k i) u hu (A i) W 0≤C*exp (-ε*A i):=by
  obtain ⟨ε,C,he,hC,H⟩:=macroscopic_suppression hu hb hr hv
  refine ⟨ε/2,C,by positivity,hC,?_⟩
  obtain ⟨D,pos⟩:=narrow_nonempty hu hW
  have f:=(physical_window_law hA hk hu hb hr hW).eventually_const_lt (show β-ε/2<β by linarith)
  filter_upwards [f,hA.eventually_gt_atTop 0,hA.eventually_ge_atTop D,hk.eventually_ge_atTop 2] with i hi a d κ
  have p:=pos _ κ _ d
  have e:exp ((β-ε/2)*A i)≤shellCount (k i) u hu (A i) W 0:=by
    rw [←exp_log p];exact exp_le_exp.mpr ((lt_div_iff₀ a).mp hi).le
  rw [div_le_iff₀ p]
  calc _≤C*exp ((β-ε)*A i):=(macrowindow_le _ hu _ _ _).trans (H _ _ a.le)
       _=C*exp (-(ε/2)*A i)*exp ((β-ε/2)*A i):=by rw [mul_assoc,←exp_add];congr 2;ring
       _≤_:=mul_le_mul_of_nonneg_left e (by positivity)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.resolved_subextensive
#print axioms LQG.Phenomenology.Horizon.AllSpin.resolved_relative_penalty
