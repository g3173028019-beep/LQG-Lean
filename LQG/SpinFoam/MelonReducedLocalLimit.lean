import LQG.SpinFoam.MelonReducedAbel
import LQG.SpinFoam.MelonOffPoleBound

/-! The q→1 limit of the actual contracted graph on any set of
configurations whose six return factors stay a fixed distance from the
resonant value one. Unlike the pre-contraction off-pole bound this uses
quartic closed-face denominators, after the exact sixteen resolutions
have been integrated out. Includes unbounded group boosts. -/
namespace LQG.SpinFoam.Melon
open Complex Filter MeasureTheory Finset Set
open scoped Topology
noncomputable section

lemma reduced_num_bound {z : ℂ} (h : ‖z‖ ≤ 1) :
    ‖1+4*z+z^2‖ ≤ 6 := by
  have H := (norm_add_le ((1:ℂ)+4*z) (z^2)).trans
    (add_le_add_right (norm_add_le (1:ℂ) (4*z)) _)
  simp only [norm_one,norm_mul,norm_pow] at H
  norm_num at H
  exact H.trans (by nlinarith [pow_le_one₀ (norm_nonneg z) h (n:=2)])

lemma reduced_pole_bound (q s : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (s0 : 0 < s) {z : ℂ} (z1 : ‖z‖ ≤ 1) (sep : s ≤ ‖1-z‖) :
    ‖kernel ((q:ℂ)*z)‖ ≤ 6/(s/2)^4 := by
  have mag : ‖(q:ℂ)*z‖ ≤ 1 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg q0]
    exact mul_le_one₀ q1 (norm_nonneg _) z1
  have den : s/2 ≤ ‖1-(q:ℂ)*z‖ := by
    linarith [radial_denominator q q0 q1 z1]
  rw [kernel,norm_div,norm_pow]
  exact div_le_div₀ (by norm_num) (reduced_num_bound mag) (by positivity)
    (pow_le_pow_left₀ (by positivity) den 4)

def reducedAway (γ s : ℝ) : Set XY := {x | ∀ e : Internal, s ≤ ‖1-returnPhase γ x e‖}

lemma reduced_away_meas (γ s : ℝ) : MeasurableSet (reducedAway γ s) := by
  simp only [reducedAway,Set.setOf_forall]
  exact MeasurableSet.iInter (fun e => measurableSet_le measurable_const
    (measurable_const.sub (returned_meas γ e)).norm)

lemma kernel_meas : Measurable kernel := by unfold kernel;fun_prop

lemma kernel_cont_at {z : ℂ} (h : z ≠ 1) : ContinuousAt kernel z := by
  unfold kernel
  have den : Continuous fun w : ℂ => (1-w)^4 := by fun_prop
  have num : Continuous fun w : ℂ => 1+4*w+w^2 := by fun_prop
  exact num.continuousAt.div den.continuousAt (pow_ne_zero _ (sub_ne_zero.mpr h.symm))

attribute [local irreducible] reducedPre reducedBase pairVolume returnPhase

lemma integrated3_meas (q γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) :
    Measurable (integrated3 q γ b A B ca cb) := by
  unfold integrated3
  exact (measurable_const.mul (reduced_meas γ b A B)).mul
    (Finset.measurable_prod _ (fun e _ => kernel_meas.comp (measurable_const.mul (returned_meas γ e))))

theorem contracted_local_limit (γ s : ℝ) (hs : 0<s) (b : External→ℕ)
    (A B : Boundary) (ca cb : ℕ) :
    Tendsto (fun q : ℝ => ∫ x in reducedAway γ s, integrated3 q γ b A B ca cb x ∂V)
      (𝓝[Icc 0 1] 1)
      (𝓝 (∫ x in reducedAway γ s, integrated3 1 γ b A B ca cb x ∂V)) := by
  let C := 6/(s/2)^4
  let R := reducedAway γ s
  have Ms := reduced_away_meas γ s
  have C0 : 0≤C := by unfold C;positivity
  have major : Integrable (fun x : XY => (‖reducedPre γ b ca cb‖*pairVolume x)*
      C^(Fintype.card Internal)) (V.restrict R) := ((volume_L1.const_mul _).mul_const _).restrict
  refine tendsto_integral_filter_of_dominated_convergence (μ := V.restrict R)
    (F := fun q : ℝ => integrated3 q γ b A B ca cb) _
    (Eventually.of_forall (fun q => (integrated3_meas q γ b A B ca cb).aestronglyMeasurable)) ?_ major ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem Ms] with x hx
    simp only [integrated3,norm_mul,norm_prod]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (reduced_bound γ b A B x) (norm_nonneg _))
      _ (by positivity) (mul_nonneg (norm_nonneg _) (volume_pos x).le)
    calc _ ≤ ∏ _e : Internal,C := prod_le_prod₀ (fun _ _ => norm_nonneg _)
           (fun e _ => reduced_pole_bound q s hq.1 hq.2 hs (return_contraction γ x e) (hx e))
         _ = _ := by simp
  · filter_upwards [ae_restrict_mem Ms] with x hx
    have each (e : Internal) : ContinuousAt (fun q : ℝ => kernel ((q:ℂ)*returnPhase γ x e)) 1 := by
      have ne : returnPhase γ x e ≠ 1 := fun eq => by
        have h := hx e
        rw [eq,sub_self,norm_zero] at h
        linarith
      have rc : ContinuousAt (fun q : ℝ => (q:ℂ)*returnPhase γ x e) 1 := by fun_prop
      have kc : ContinuousAt kernel ((↑(1:ℝ):ℂ)*returnPhase γ x e) := by
        simpa only [ofReal_one,one_mul] using kernel_cont_at ne
      exact ContinuousAt.comp (f:=fun q:ℝ=>(q:ℂ)*returnPhase γ x e) kc rc
    unfold integrated3
    exact tendsto_const_nhds.mul (tendsto_finsetProd univ (fun e _ => (each e).continuousWithinAt))

#print axioms contracted_local_limit
end
end LQG.SpinFoam.Melon
