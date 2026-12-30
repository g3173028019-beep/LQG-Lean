import LQG.Continuum.Condensation
import LQG.Continuum.BoostStability
/-! Couple the microscopic face probability to the independent sharp boost
Hessian (Han 2612.40411v1 Eq.(17)). Its least coefficient grows linearly with
m; the negative measure term remains in the finite formula. -/
noncomputable section
open Filter
open scoped Topology BigOperators
open LQG.Continuum.HanFace LQG.Continuum.BoostSite LQG.Continuum.BoostStability
namespace LQG.Continuum.Transfer

theorem site_between {A:ℕ} (hA:0<A) (n:Occupation A) :
    3*halfOcc hA n ≤ siteObservable n ∧ siteObservable n≤(energy n:ℝ) := by
  let z : Fin A := ⟨0,hA⟩
  constructor
  · have h := Finset.single_le_sum (s:=Finset.univ) (a:=z)
      (f:=fun i:Fin A => ((n i).val:ℝ)*((i.val:ℝ)+3))
      (fun i _ => by positivity) (Finset.mem_univ z)
    simpa [siteObservable,z,halfOcc,mul_comm] using h
  · unfold siteObservable energy; push_cast
    apply Finset.sum_le_sum;intro i _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp [cas];nlinarith

theorem site_band {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    (A:ℝ)-depletion l ≤ mean l A siteObservable ∧ mean l A siteObservable≤A := by
  constructor
  · have h := mean_mono_on hA hl (fun n _ => (site_between (by omega:0<A) n).1)
    rw [mean_scale] at h
    linarith [(half_condensate hA hl hs).2]
  · rw [← mean_const hA hl (A:ℝ)]
    apply mean_mono_on hA hl;intro n hn
    exact (site_between (by omega) n).2.trans (by exact_mod_cast (Finset.mem_filter.mp hn).2.2)

def softCoeff (γ S:ℝ) := (1+γ^2)*S*BoostSite.gap/12 - 1/3

/-- The smallest coefficient of the actual pinned 24-corner quadratic form,
including the rapidity measure, with a nonzero direction that attains it. -/
theorem soft_spectrum (γ S:ℝ) (hS:0≤S) :
    (∀ u p m, softCoeff γ S*mass u p m ≤ effectiveQ γ S u p m) ∧
    ∃ u p m, 0<mass u p m ∧ softCoeff γ S*mass u p m=effectiveQ γ S u p m := by
  constructor
  · intro u p m; unfold softCoeff effectiveQ
    have h := mul_le_mul_of_nonneg_left (grounded_gap u p m) (show 0≤(1+γ^2)*S/12 by positivity)
    linarith only [h]
  · refine ⟨Real.sqrt 10-2,fun _ => 1, fun _ => 1,saturated.1,?_⟩
    unfold softCoeff effectiveQ;rw [saturated.2];ring

theorem site_limit {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    Tendsto (fun m:ℕ => mean l (3*m+1) siteObservable/(m:ℝ)) atTop (𝓝 3) := by
  have h0 : Tendsto (fun m:ℕ => 1/(m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun m:ℕ => 3+(1-depletion l)*(1/(m:ℝ))) atTop (𝓝 3) := by
    simpa using (tendsto_const_nhds (x:=(3:ℝ))).add (h0.const_mul (1-depletion l))
  have hhi : Tendsto (fun m:ℕ => 3+1/(m:ℝ)) atTop (𝓝 3) := by
    simpa using (tendsto_const_nhds (x:=(3:ℝ))).add h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [eventually_ge_atTop 1] with m hm
    have H := site_band (A:=3*m+1) (by omega) hl hs
    push_cast at H
    have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    field_simp [hm'.ne'] <;> nlinarith [H.1,H.2]

theorem soft_gap_limit (γ:ℝ) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    Tendsto (fun m:ℕ => softCoeff γ (mean l (3*m+1) siteObservable)/(m:ℝ))
      atTop (𝓝 ((1+γ^2)*BoostSite.gap/4)) := by
  have h := (site_limit hl hs).const_mul ((1+γ^2)*BoostSite.gap/12)
  have h0 : Tendsto (fun m:ℕ => 1/(m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hh := h.sub (h0.const_mul ((3:ℝ)⁻¹))
  convert hh using 1
  · funext m; unfold softCoeff; ring
  · congr 1;ring

/-- All positive-mass rapidity directions eventually have positive quadratic
action, uniformly across directions, for any real γ; not global boost control. -/
theorem eventually_pinned_positive (γ:ℝ) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    ∀ᶠ m:ℕ in atTop, ∀ u p v, 0<mass u p v →
       0<effectiveQ γ (mean l (3*m+1) siteObservable) u p v := by
  have hG : 0<BoostSite.gap := by
    unfold BoostSite.gap
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
    nlinarith [Real.sqrt_nonneg 10]
  have hP : 0<(1+γ^2)*BoostSite.gap/4 := by positivity
  filter_upwards [(soft_gap_limit γ hl hs).eventually (lt_mem_nhds hP), eventually_ge_atTop 1] with m hm hm'
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hc : 0<softCoeff γ (mean l (3*m+1) siteObservable) := (div_pos_iff_of_pos_right hmp).1 hm
  have hS : 0≤mean l (3*m+1) siteObservable := by
    unfold mean moment;apply div_nonneg _ (positive_partition hl (by omega)).le
    apply Finset.sum_nonneg;intro n _
    apply mul_nonneg _ (positive_weight hl n).le
    exact Finset.sum_nonneg (fun i _ => by positivity)
  intro u p v hf
  exact lt_of_lt_of_le (mul_pos hc hf) ((soft_spectrum γ _ hS).1 u p v)

#print axioms soft_gap_limit
#print axioms eventually_pinned_positive
end LQG.Continuum.Transfer
