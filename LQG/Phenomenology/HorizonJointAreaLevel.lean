import LQG.Phenomenology.HorizonMovingLevelBounds

/-! # The large-area all-spin entropy slope for any diverging level
Simultaneously let the actual (continuous) area budget and the integer
SU(2) Chern–Simons level grow, at arbitrary relative rates. Monotone
inclusion of every fixed smaller fusion category controls the lower
entropy; the uniform cold bound controls the upper entropy. This proves
a joint limit for the actual cumulative vacuum count, rather than just
a limit of canonical pressure roots. It is not a uniform statement on
logarithmic corrections or individual area eigenvalues.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real Set Filter
open scoped Topology
noncomputable section

theorem joint_entropy_rate {ι : Type*} {l : Filter ι} {A : ι→ℝ} {k : ι→ℕ}
    (hA:Tendsto A l atTop) (hk:Tendsto k l atTop)
    {u β : ℝ} (hu:0<u) (hb:0<β) (hR:classicalPressure u β=1) :
    Tendsto (fun i=>log (micro (k i) u hu (A i) 0:ℝ)/A i) l (𝓝 β) := by
  have hRoots (m : ℕ) : ∃x:ℝ,2≤m→ 0<x ∧ pressure m u 0 x=1 := by
    by_cases hm:2≤m
    · obtain ⟨x,hx,_⟩:=critical_exists_unique hm hu
      exact ⟨x,fun _=>hx⟩
    · exact ⟨0,fun h=>False.elim (hm h)⟩
  choose B hB using hRoots
  have hlim:=critical_coefficients_converge hu hb hR hB
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨m,hxm,hm⟩:=((hlim.eventually_const_lt hx).and (eventually_ge_atTop (2:ℕ))).exists
    obtain ⟨L,H,hF⟩:=entropy_bounded_remainder hm hu (hB m hm).1 (hB m hm).2
    have hlt:Tendsto (fun i=>B m+L/A i) l (𝓝 (B m)):=by
      simpa only [add_zero] using ((hA.const_div_atTop L).const_add (B m))
    filter_upwards [hlt.eventually_const_lt hxm,hA.eventually_ge_atTop (maxStep m u),
      hA.eventually_gt_atTop (0:ℝ),hk.eventually_ge_atTop m] with i hi hiM hiA hik
    have hlow:=(hF _ hiM).1
    have hpos : (0:ℝ)<micro m u hu (A i) 0:=lt_of_lt_of_le (by norm_num) (micro_vac_pos m hu hiA.le)
    have hcount:=log_le_log hpos (micro_level_mono hik hu (A i) hiA.le 0 (Nat.zero_le m))
    apply hi.trans_le ((le_div_iff₀ hiA).mpr ?_)
    rw [add_mul,div_mul_cancel₀ _ hiA.ne'];linarith
  · intro y hy
    obtain ⟨t,hbt,hty⟩:=exists_between hy
    have hP : classicalPressure u t<1:=hR ▸ classic_strict hu hb hbt
    let K:=(1-classicalPressure u t)⁻¹
    have hK:0<K:=inv_pos.mpr (sub_pos.mpr hP)
    have hupp:Tendsto (fun i=>t+log K/A i) l (𝓝 t):=by
      simpa only [add_zero] using ((hA.const_div_atTop (log K)).const_add t)
    filter_upwards [hupp.eventually_lt_const hty,hA.eventually_gt_atTop (0:ℝ)] with i hi hAi
    have hcnt:=uniform_cold_bound hu (hb.trans hbt) hP (k i) (A i) hAi.le 0 (Nat.zero_le _)
    have hz:character (k i) 0 0=1:=by simp [character,mode,(mode_sine_pos (k:=k i) (d:=0) (by omega)).ne']
    rw [hz,mul_one] at hcnt
    have hpos : (0:ℝ)<micro (k i) u hu (A i) 0:=lt_of_lt_of_le (by norm_num) (micro_vac_pos _ hu hAi.le)
    have hlog:=log_le_log hpos hcnt
    change _≤log (K*exp (t*A i)) at hlog
    rw [log_mul hK.ne' (exp_pos _).ne',log_exp] at hlog
    apply lt_of_le_of_lt ((div_le_iff₀ hAi).mpr ?_) hi
    rw [add_mul,div_mul_cancel₀ _ hAi.ne'];linarith

/-- There is a unique strictly positive macroscopic area slope shared by
all diverging-level schedules. The equation sums the full transported
color dimensions a+1 with the actual puncture spectrum. -/
theorem unique_joint_rate {u : ℝ} (hu:0<u) :
    ∃! β:ℝ, 0<β ∧ classicalPressure u β=1 ∧
      ∀(k:ℝ→ℕ), Tendsto k atTop atTop →
        Tendsto (fun A=>log (micro (k A) u hu A 0:ℝ)/A) atTop (𝓝 β) := by
  obtain ⟨β,⟨hb,hR⟩,huni⟩:=classical_root_exists_unique hu
  exact ⟨β,⟨hb,hR,fun k hk=>joint_entropy_rate tendsto_id hk hu hb hR⟩,
    fun x ⟨hx,hS,_⟩=>huni _ ⟨hx,hS⟩⟩

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.joint_entropy_rate
#print axioms LQG.Phenomenology.Horizon.AllSpin.unique_joint_rate
