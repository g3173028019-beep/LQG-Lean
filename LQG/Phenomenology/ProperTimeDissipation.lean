import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-! # A proper-time vanishing-density lemma
A monotone mean phase trapped above a barrier has finite total drop. To
deduce a *pointwise* vanishing density, and not just a sequence of small
densities, the log-density rate is controlled. This is the step that can
otherwise be hidden in an invocation of numerical late-time behavior.
-/
namespace LQG.Phenomenology.Dissipation

open Filter Topology Set
noncomputable section

theorem unit_density_estimate {r B : ℝ→ℝ} {K c : ℝ} (hK : 0≤K) (hc : 0<c)
    (hr : ∀t,0<r t) (hd : Differentiable ℝ (fun s=>Real.log (r s)))
    (hlog : ∀s,-K≤deriv (fun u=>Real.log (r u)) s)
    (hB : Differentiable ℝ B) (hdrop : ∀s,deriv B s≤ -c*r s) (t : ℝ) :
    r t ≤ (Real.exp K/c)*(B t-B (t+1)) := by
  obtain ⟨s,hs,hdB⟩ := exists_deriv_eq_slope B (show t<t+1 by linarith)
    hB.continuous.continuousOn hB.differentiableOn
  obtain ⟨v,_,he⟩ := exists_deriv_eq_slope (fun u=>Real.log (r u)) hs.1
    hd.continuous.continuousOn hd.differentiableOn
  have hl := hlog v
  rw [he] at hl
  have hlin := (le_div_iff₀ (sub_pos.mpr hs.1)).mp hl
  have hlogratio : Real.log (r t/r s)≤K := by
    rw [Real.log_div (hr t).ne' (hr s).ne']
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hs.2.le)]
  have hratio : r t/r s≤Real.exp K := by
    simpa only [Real.exp_log (div_pos (hr t) (hr s))] using Real.exp_le_exp.mpr hlogratio
  have hr' := (div_le_iff₀ (hr s)).mp hratio
  have h := hdrop s
  rw [hdB,show t+1-t=1 by ring,div_one] at h
  calc
    r t ≤ Real.exp K*r s := hr'
    _ ≤ (Real.exp K/c)*(B t-B (t+1)) := by
      have h' : r s ≤ (B t-B (t+1))/c := (le_div_iff₀ hc).mpr (by linarith)
      calc
        _ ≤ Real.exp K*((B t-B (t+1))/c) := mul_le_mul_of_nonneg_left h' (Real.exp_pos K).le
        _ = _ := by ring

/-- Connected trajectories cannot cross an inaccessible boundary point. -/
theorem remains_above {B : ℝ→ℝ} {a t0 : ℝ} (hB : Continuous B)
    (hs : a<B t0) (hne : ∀t,B t≠a) : ∀t,a<B t := by
  intro t
  by_contra! h
  obtain ⟨v,hv⟩ := intermediate_value_univ t t0 hB (show a∈Icc (B t) (B t0) from ⟨h,hs.le⟩)
  exact hne v hv

theorem positive_density_vanishes {r B : ℝ→ℝ} {K c a : ℝ}
    (hK : 0≤K) (hc : 0<c) (hr : ∀t,0<r t) (hd : Differentiable ℝ (fun s=>Real.log (r s)))
    (hlog : ∀s,-K≤deriv (fun u=>Real.log (r u)) s) (hB : Differentiable ℝ B)
    (hdrop : ∀s,deriv B s≤ -c*r s) (hlo : ∀s,a≤B s) :
    ∃ b, a≤b ∧ (∀s,b≤B s) ∧ Tendsto B atTop (𝓝 b) ∧ Tendsto r atTop (𝓝 0) := by
  have hdec : Antitone B := antitone_of_deriv_nonpos hB (fun t =>
    (hdrop t).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (hr t).le))
  have hbd : BddBelow (range B) := ⟨a,fun _ ⟨s,hs⟩=>hs ▸ hlo s⟩
  let b := ⨅s,B s
  have ht : Tendsto B atTop (𝓝 b) := tendsto_atTop_ciInf hdec hbd
  have hs : Tendsto (fun t : ℝ=>B (t+1)) atTop (𝓝 b) :=
    ht.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
  have hz : Tendsto (fun t=>Real.exp K/c*(B t-B (t+1))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (ht.sub hs).const_mul (Real.exp K/c)
  refine ⟨b, le_ciInf hlo, fun s=>ciInf_le hbd s, ht, ?_⟩
  exact squeeze_zero (fun t=>(hr t).le) (unit_density_estimate hK hc hr hd hlog hB hdrop) hz

end
end LQG.Phenomenology.Dissipation

#print axioms LQG.Phenomenology.Dissipation.positive_density_vanishes
