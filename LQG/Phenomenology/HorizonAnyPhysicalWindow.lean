import LQG.Phenomenology.HorizonNarrowAreaCover
import LQG.Phenomenology.HorizonFixedPhysicalWindow

/-! # All positive fixed physical area resolutions recover the stationary slope
The actual number of fusion states in (A−W,A] eventually never vanishes,
even for arbitrarily small fixed W>0, at any level k≥2. For any simultaneous
A,k→∞, its entropy per area tends to the unique root computed using every
puncture colour. Neither a shrinking experiment W(A) nor a single area
eigenvalue follows. The return-loop comparison costs are not uniform in W. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem narrow_nonempty {u W:ℝ}(hu:0<u)(hW:0<W):
    ∃D:ℝ,∀(k:ℕ),2≤k→∀ A:ℝ,D≤A→0<shellCount k u hu A W 0:=by
  obtain ⟨D,N,hn,H⟩:=narrow_cover hu hW
  refine ⟨D,?_⟩;intro k hk A hA
  exact pos_of_mul_pos_right ((band_count_pos (by omega : 1≤k) hu (sub_nonneg.mpr hA) le_rfl).trans_le (H k hk A)) (Nat.cast_nonneg _)

theorem physical_window_law {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop){u β W:ℝ}
    (hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hW:0<W):
    Tendsto (fun i=>log (shellCount (k i) u hu (A i) W 0)/A i) l (𝓝 β):=by
  obtain ⟨D,N,hn,cover⟩:=narrow_cover hu hW
  have hN:0<(N:ℝ):=Nat.cast_pos.mpr hn
  let B:=fun i=>A i-D
  have hB:Tendsto B l atTop:=by simpa [B,sub_eq_add_neg] using (tendsto_atTop_add_const_right l (-D) hA)
  have hrat:Tendsto (fun i=>B i/A i) l (𝓝 1):=by
    have v:=(tendsto_const_nhds (x:=(1:ℝ))).sub (hA.const_div_atTop D);rw [sub_zero] at v
    apply v.congr';filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold B;rw [sub_div,div_self hi.ne']
  have lo:Tendsto (fun i=>log (shellCount (k i) u hu (B i) (bandWidth u) 0)/A i) l (𝓝 β):=by
    have h:=(band_entropy_rate hB hk hu hb hr le_rfl).mul hrat;rw [mul_one] at h
    apply h.congr';filter_upwards [hB.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  have lower:=lo.sub (hA.const_div_atTop (log N));rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (joint_entropy_rate hA hk hu hb hr)
  · filter_upwards [hB.eventually_gt_atTop 0,hk.eventually_ge_atTop 2,hA.eventually_gt_atTop 0] with i b K a
    have p:=band_count_pos (by omega:1≤k i) hu b.le (le_refl (bandWidth u))
    have C:=cover _ K (A i)
    have q:0<shellCount (k i) u hu (A i) W 0:=pos_of_mul_pos_right (p.trans_le C) hN.le
    have H:=log_le_log p C;rw [log_mul hN.ne' q.ne'] at H
    change log (shellCount (k i) u hu (B i) (bandWidth u) 0)/A i-log N/A i≤_
    rw [←sub_div];apply div_le_div_of_nonneg_right _ a.le;change _≤log (N:ℝ)+_ at H;linarith only [H]
  · obtain ⟨D',hp⟩:=narrow_nonempty hu hW
    filter_upwards [hA.eventually_ge_atTop D',hk.eventually_ge_atTop 2,hA.eventually_gt_atTop 0] with i t K a
    exact div_le_div_of_nonneg_right (log_le_log (hp _ K _ t) (shell_le_cumulative _ hu _ _ _)) a.le

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.physical_window_law
#print axioms LQG.Phenomenology.Horizon.AllSpin.narrow_nonempty
