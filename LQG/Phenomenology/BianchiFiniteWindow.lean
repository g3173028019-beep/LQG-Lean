import LQG.Phenomenology.BianchiLiftedFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # No finite-time escape from the physical chart
A cutoff has a globally Lipschitz compactly supported field. Solve it
on any prescribed finite clock window. The radial bound on the *actual*
lift is independent of the cutoff size, so on that window the cutoff is
identically one on the constructed trajectory, not an alternative model.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge Real Set Metric
open scoped NNReal
noncomputable section

theorem forward_lift_bound {M : Model} {p x : ℝ} (hx : 0≤x)
    {v : Chart} {f : ℝ→Chart} {a : ℝ→ℝ} (h0 : f 0=v)
    (hd : ∀s∈Icc 0 x, HasDerivAt f (a s•drift M p (f s)) s)
    (ha : ∀s∈Icc 0 x, |a s|≤1) :
    ‖lift (f x)‖≤‖lift v‖*exp (growthK M p*x) := by
  let g:=lift∘f
  let g' := fun s=>a s•liftedRate M p (f s)
  have hg s (hs:s∈Icc 0 x) : HasDerivAt g (g' s) s:=lifted_differential (hd _ hs)
  have hn s (hs:s∈Ico 0 x) : ‖g' s‖≤growthK M p*‖g s‖+0:=by
    rw [add_zero,norm_smul]
    calc abs (a s) *‖liftedRate M p (f s)‖≤1*‖liftedRate M p (f s)‖:=
            mul_le_mul_of_nonneg_right (ha _ (Ico_subset_Icc_self hs)) (norm_nonneg _)
         _ ≤ _ :=by simpa only [g,Function.comp_apply,one_mul] using lift_growth M p (f s)
  have hh:=norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn hg) (fun s hs=>(hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (show ‖g 0‖≤‖lift v‖ by simp [g,h0]) hn x (show x∈Icc 0 x from ⟨hx,le_refl _⟩)
  simpa [g,gronwallBound_ε0] using hh

theorem symmetric_lift_bound {M : Model} {p T t : ℝ} (ht : t∈Ioo (-T) T)
    {v : Chart} {f : ℝ→Chart} {a : ℝ→ℝ} (h0 : f 0=v)
    (hd : ∀s∈Ioo (-T) T, HasDerivAt f (a s•drift M p (f s)) s)
    (ha : ∀s, |a s|≤1) :
    ‖lift (f t)‖≤‖lift v‖*exp (growthK M p*T) := by
  have hT:0<T:=by linarith [ht.1,ht.2]
  have liftTime {x} (hx:x≤T) : ‖lift v‖*exp (growthK M p*x)≤‖lift v‖*exp (growthK M p*T):=by
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (constants_pos M p).2.2.le)) (norm_nonneg _)
  by_cases h:0≤t
  · exact (forward_lift_bound h h0
      (fun s hs=>hd s ⟨by linarith [hs.1],hs.2.trans_lt ht.2⟩)
      (fun s _=>ha s)).trans (liftTime ht.2.le)
  · have hn : 0≤ -t:=by linarith
    have h0' : (fun s=>f (-s)) 0=v:=by simpa using h0
    have hh s (hs:s∈Icc 0 (-t)) : HasDerivAt (fun x=>f (-x)) ((-a (-s))•drift M p (f (-s))) s := by
      have hd':=hd (-s) ⟨by linarith [ht.1,hs.2],by linarith [hs.1]⟩
      simpa [Function.comp_def,smul_smul] using hd'.scomp s (hasDerivAt_id s).neg
    have he:=forward_lift_bound (M:=M) (p:=p) (f:=fun s : ℝ=>f (-s)) (a:=fun s : ℝ=>-a (-s)) (v:=v) hn h0' hh (fun s _=>by simpa only [abs_neg] using ha (-s))
    simpa using he.trans (liftTime (by linarith [ht.1]))

theorem clipped_window (M : Model) (p : ℝ) (v : Chart) {T : ℝ} (hT : 0<T)
    (χ : ContDiffBump (0:Chart)) :
    ∃ f : ℝ→Chart, f 0=v ∧ ∀s∈Ioo (-T) T, HasDerivAt f (χ (f s)•drift M p (f s)) s := by
  let X:=fun v:Chart=>χ v•drift M p v
  have hX : ContDiff ℝ 1 X:=χ.contDiff.smul (smooth_drift M p)
  have hc : HasCompactSupport X:=χ.hasCompactSupport.smul_right
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc hX (by norm_num)
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hX.continuous
  let L:ℝ≥0:=⟨max 0 B,le_max_left _ _⟩
  let R:ℝ≥0 := L*⟨T,hT.le⟩
  let zero:Icc (-T) T:=⟨0,by constructor <;> linarith⟩
  have H : IsPicardLindelof (fun _ : ℝ=>X) zero v R 0 L K := by
    constructor
    · exact fun _ _=>hK.lipschitzOnWith
    · exact fun _ _=>continuousOn_const
    · exact fun _ _ z _=>(hB z).trans (le_max_right _ _)
    · change (L:ℝ)*max (T-0) (0- -T)≤ (R:ℝ)-0
      simp [R];exact le_rfl
  obtain ⟨f,hf,hd⟩:=H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f,hf,fun s hs=>(hd _ (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

/-- Uncut physical Hamilton equations on arbitrarily large proper-time
windows. There is no low-shear or zero Hamiltonian assumption here. -/
theorem physical_window (M : Model) (p : ℝ) (v : Chart) {T : ℝ} (hT : 0<T) :
    ∃ f : ℝ→Chart, f 0=v ∧ ∀s∈Ioo (-T) T, HasDerivAt f (drift M p (f s)) s := by
  let R:=‖lift v‖*exp (growthK M p*T)+1
  have hR:0<R:=by unfold R;positivity
  let χ:ContDiffBump (0:Chart):=⟨R,R+1,hR,by linarith⟩
  obtain ⟨f,hf,hd⟩:=clipped_window M p v hT χ
  refine ⟨f,hf,?_⟩
  intro s hs
  have ha (t : ℝ) : |χ (f t)|≤1:=by rw [abs_of_nonneg χ.nonneg];exact χ.le_one
  have hbound:=symmetric_lift_bound hs hf hd ha
  have hmem : f s∈closedBall (0:Chart) χ.rIn:=by
    rw [mem_closedBall,dist_zero_right]
    change ‖f s‖≤‖lift v‖*exp (growthK M p*T)+1
    exact (norm_fst_le (lift (f s))).trans (hbound.trans (by linarith))
  simpa only [χ.one_of_mem_closedBall hmem,one_smul] using hd s hs

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.physical_window
