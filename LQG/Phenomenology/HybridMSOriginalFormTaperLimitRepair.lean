import LQG.Phenomenology.HybridMSOriginalFormTaperRepair

/-! The actual original finite geometry taper converges in the full Q
form graph, not merely componentwise. The only inputs are ordinary
Hilbert and exact original weighted bond square-summability. -/
namespace LQG.Phenomenology.HybridMSOriginalFormTaperLimitRepair
open HybridMSOriginalFormTaperRepair
open HybridMSOriginalEnergyRepair (grad)
open Filter
open scoped Topology BigOperators
set_option maxHeartbeats 350000

lemma summable_true_tail_limit (a : ℕ→ℝ) (ha : Summable a) :
    Tendsto (fun N : ℕ=>∑' k : ℕ,a (k+N)) atTop (𝓝 0) := by
  have h := ha.hasSum.tendsto_sum_nat.const_sub (∑' n : ℕ,a n)
  convert h using 1
  · funext N
    have he := ha.sum_add_tsum_nat_add N
    linarith
  · ring

lemma true_zero_prefix_sum (f : ℕ→ℝ) (hf : Summable f) (N : ℕ) (hz : ∀ n<N,f n=0) :
    (∑' n,f n)=∑' k : ℕ,f (k+N) := by
  have he := hf.sum_add_tsum_nat_add N
  have h0 : (∑ n ∈ Finset.range N,f n)=0 :=
    Finset.sum_eq_zero (fun n hn=>hz n (Finset.mem_range.mp hn))
  rw [h0,zero_add] at he
  exact he.symm

theorem actual_taper_norm_bound (N : ℕ) (hN : 0<N) (f : ℕ→ℂ)
    (hf : Summable (fun n=>‖f n‖^2)) :
    Summable (fun n=>‖rem N f n‖^2) ∧
      (∑' n,‖rem N f n‖^2)≤∑' k : ℕ,‖f (k+N)‖^2 := by
  have hs := hf.of_nonneg_of_le (fun _=>sq_nonneg _) (rem_bound N f)
  refine ⟨hs,?_⟩
  rw [true_zero_prefix_sum _ hs N (by
    intro n hn;rw [rem_inner N hN f n (by omega)];simp)]
  exact ((summable_nat_add_iff N).mpr hs).tsum_le_tsum
    (fun k=>rem_bound N f (k+N)) ((summable_nat_add_iff N).mpr hf)

theorem actual_taper_gradient_bound (c : ℝ) (hc : 0≤c) (N : ℕ) (hN : 0<N) (f : ℕ→ℂ)
    (hf : Summable (fun n=>‖f n‖^2)) (hG : Summable (fun n=>‖grad c f n‖^2)) :
    Summable (fun n=>‖grad c (rem N f) n‖^2) ∧
      (∑' n,‖grad c (rem N f) n‖^2)≤
        2*(∑' k : ℕ,‖grad c f (k+N)‖^2)+8*c*(∑' k : ℕ,‖f (k+N)‖^2) := by
  have hdom := (hG.mul_left 2).add (hf.mul_left (8*c))
  have hs := hdom.of_nonneg_of_le (fun _=>sq_nonneg _) (actual_taper_energy_point c hc N hN f)
  refine ⟨hs,?_⟩
  rw [true_zero_prefix_sum _ hs N (by
    intro n hn;rw [actual_taper_zero_bonds c N hN f n hn];simp)]
  have hf' := (summable_nat_add_iff N).mpr hf
  have hG' := (summable_nat_add_iff N).mpr hG
  calc
    _ ≤ ∑' k : ℕ,(2*‖grad c f (k+N)‖^2+8*c*‖f (k+N)‖^2) :=
      ((summable_nat_add_iff N).mpr hs).tsum_le_tsum
       (fun k=>actual_taper_energy_point c hc N hN f (k+N)) ((hG'.mul_left 2).add (hf'.mul_left (8*c)))
    _ = _ := by rw [(hG'.mul_left 2).tsum_add (hf'.mul_left (8*c)),tsum_mul_left,tsum_mul_left]

/-- Every actual square-summable geometry column with square-summable
true physical bond gradient is approached by genuine finite geometry
columns in both Hilbert and Q form norms. -/
theorem actual_form_core_taper_limit (c : ℝ) (hc : 0≤c) (f : ℕ→ℂ)
    (hf : Summable (fun n=>‖f n‖^2)) (hG : Summable (fun n=>‖grad c f n‖^2)) :
    Tendsto (fun N : ℕ=> (∑' n,‖rem N f n‖^2)+(∑' n,‖grad c (rem N f) n‖^2)) atTop (𝓝 0) := by
  have hfn := summable_true_tail_limit (fun n=>‖f n‖^2) hf
  have hgn := summable_true_tail_limit (fun n=>‖grad c f n‖^2) hG
  have hlim : Tendsto (fun N : ℕ=> (∑' k : ℕ,‖f (k+N)‖^2)+
      2*(∑' k : ℕ,‖grad c f (k+N)‖^2)+8*c*(∑' k : ℕ,‖f (k+N)‖^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((hfn.add (hgn.const_mul 2)).add (hfn.const_mul (8*c)))
  apply squeeze_zero' (Eventually.of_forall (fun N=>add_nonneg (tsum_nonneg (fun _=>sq_nonneg _))
    (tsum_nonneg (fun _=>sq_nonneg _)))) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hN' : 0<N := by omega
  have h1 := (actual_taper_norm_bound N hN' f hf).2
  have h2 := (actual_taper_gradient_bound c hc N hN' f hf hG).2
  linarith

/-- Concrete finite-core approximation in the original form metric. -/
theorem actual_form_core_approximation (c : ℝ) (hc : 0≤c) (f : ℕ→ℂ)
    (hf : Summable (fun n=>‖f n‖^2)) (hG : Summable (fun n=>‖grad c f n‖^2))
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,0<N ∧ (∀ n,2*N≤n→cut N f n=0) ∧
      (∑' n,‖rem N f n‖^2)+(∑' n,‖grad c (rem N f) n‖^2)<ε := by
  have h := (tendsto_order.1 (actual_form_core_taper_limit c hc f hf hG)).2 ε hε
  obtain ⟨N,hN⟩ := (h.and (eventually_ge_atTop (1:ℕ))).exists
  exact ⟨N,by omega,cut_actual_finite N f,hN.1⟩

#print axioms actual_taper_norm_bound
#print axioms actual_taper_gradient_bound
#print axioms actual_form_core_taper_limit
#print axioms actual_form_core_approximation
end LQG.Phenomenology.HybridMSOriginalFormTaperLimitRepair
