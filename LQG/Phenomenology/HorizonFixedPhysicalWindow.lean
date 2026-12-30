import LQG.Phenomenology.HorizonVacuumAreaBands
import LQG.Phenomenology.HorizonJointAreaLevel

/-! # Fixed-area resolved stationary entropy, without assuming an area density
For an interval at least the cost of a spin-half return cycle, the actual
microstate count has the same leading area law as the cumulative count.
No smooth interpolation of the nonuniform spectrum or Tauberian input. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem shell_le_cumulative (k:ℕ){u:ℝ}(hu:0<u)(A w:ℝ)(c:ℕ):
    shellCount k u hu A w c ≤ stateCount k u hu A c:=by
  unfold shellCount;exact sub_le_self _ (Nat.cast_nonneg _)

theorem band_count_pos {k:ℕ}(hk:1≤k){u A W:ℝ}(hu:0<u)(hA:0≤A)(hW:bandWidth u≤W):
    0<shellCount k u hu A W 0:=by
  have M:0<stateCount k u hu A 0:=lt_of_lt_of_le (by norm_num) (micro_vac_pos k hu hA)
  have h:=M.trans_le (tiled_area_bound hk hu A hA)
  have r:0<1+A/bandWidth u:=by have := div_nonneg hA (band_pos hu).le;linarith
  exact (pos_of_mul_pos_right h r.le).trans_le (wider_bin hu hW 0)

theorem band_entropy_rate {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop){u β W:ℝ}
    (hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hW:bandWidth u≤W):
    Tendsto (fun i=>log (shellCount (k i) u hu (A i) W 0)/A i) l (𝓝 β):=by
  let h:=bandWidth u;have hp:0<h:=band_pos hu
  have x:Tendsto (fun i=>1+A i/h) l atTop:=by
    have H:=(tendsto_const_mul_atTop_of_pos (inv_pos.mpr hp)).mpr hA
    simpa [div_eq_inv_mul] using (tendsto_atTop_add_const_left _ (1:ℝ) H)
  have er:Tendsto (fun i=>log (1+A i/h)/A i) l (𝓝 0):=by
    have H:=(tendsto_pow_log_div_mul_add_atTop h (-h) 1 hp.ne').comp x
    apply H.congr;intro i;dsimp;rw [pow_one];congr 1;field_simp [hp.ne'];ring
  have M:=joint_entropy_rate hA hk hu hb hr
  have lo:=M.sub er;rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo M
  · filter_upwards [hA.eventually_gt_atTop 0,hk.eventually_ge_atTop 1] with i hi hj
    have S:=band_count_pos hj hu hi.le hW
    have t:=tiled_area_bound hj hu (A i) hi.le
    have hp':0<1+A i/h:=by have :=div_pos hi hp;linarith
    have b:=mul_le_mul_of_nonneg_left (wider_bin (k:=k i) (A:=A i) hu hW 0) hp'.le
    have v:0<stateCount (k i) u hu (A i) 0:=lt_of_lt_of_le (by norm_num) (micro_vac_pos _ hu hi.le)
    have H:=log_le_log v (t.trans b);rw [log_mul hp'.ne' S.ne'] at H
    change log (stateCount (k i) u hu (A i) 0)/A i-log (1+A i/h)/A i≤_
    rw [←sub_div];apply div_le_div_of_nonneg_right _ hi.le;linarith only [H]
  · filter_upwards [hA.eventually_gt_atTop 0,hk.eventually_ge_atTop 1] with i hi hj
    exact div_le_div_of_nonneg_right (log_le_log (band_count_pos hj hu hi.le hW) (shell_le_cumulative _ hu _ _ _)) hi.le

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.band_entropy_rate
