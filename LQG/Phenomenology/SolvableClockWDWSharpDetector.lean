import LQG.Phenomenology.SolvableClockWDWFiniteBands

/-! # Sum of the actual Born weights in a moving log-volume bin
For finite a≤b, the result is for the unsmeared sum over lattice sites
with a<L_n−τ≤b. The two partial endpoint cells are handled explicitly. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def sharpDetector(f:ℝ→ℂ)(s τ a b:ℝ):ℝ:=
  ∑n∈Finset.Ico (atCell (a+τ)+1) (atCell (b+τ)+1),‖latticePair f s n‖^2
def upperCell(τ x:ℝ):ℝ:=centerTime (atCell (x+τ)+1)-τ

theorem first_le(n:ℕ):log 4≤centerTime n:=by
  change log 4≤log (4*((n:ℝ)+1));exact log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
theorem cells_mono:Monotone atCell:=by
  intro a b hab;unfold atCell
  exact Nat.sub_le_sub_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hab) (by norm_num))) 1

theorem in_sharp_bin {a b τ:ℝ}(hab:a≤b)(ha:log 4≤a+τ)(n:ℕ):
    n∈Finset.Ico (atCell (a+τ)+1) (atCell (b+τ)+1) ↔ a<centerTime n-τ ∧ centerTime n-τ≤b:=by
  have inc:StrictMono centerTime:=strictMono_nat_of_lt_succ fun m=>sub_pos.mp (gap_pos m)
  have A:=(atCell_iff ha).mp rfl
  have B:=(atCell_iff (ha.trans (show a+τ≤b+τ by linarith only [hab]))).mp rfl
  rw [Finset.mem_Ico];constructor
  · rintro ⟨l,h⟩
    exact ⟨by linarith only [A.2,inc.monotone l],by linarith only [B.1,inc.monotone (Nat.le_of_lt_succ h)]⟩
  · rintro ⟨l,h⟩;constructor
    · by_contra! q
      have v:=inc.monotone (Nat.le_of_lt_succ q);linarith only [v,A.1,l]
    · by_contra! q
      have v:=inc.monotone q;linarith only [v,B.2,h]

theorem upper_limit (x:ℝ):Tendsto (fun τ=>upperCell τ x) atTop (𝓝 x):=by
  have t:Tendsto (fun τ:ℝ=>x+τ) atTop atTop:=tendsto_atTop_add_const_left atTop x tendsto_id
  have q:=((tendsto_const_nhds (x:=x)).sub (endpoint_error.comp t)).add (gap_zero.comp (index_escapes.comp t))
  rw [sub_zero,add_zero] at q;apply q.congr;intro τ;dsimp [upperCell,clockGap];ring

theorem interval_bound {f:ℝ→ℂ}(F:ResolvedInput f)(s τ a b:ℝ):
    IntervalIntegrable (fun x=>resolvedDensity f s (x+τ)) volume a b:=by
  apply (intervalIntegrable_const (c:=2*(packetCeiling f)^2)).mono_fun' ((readout_meas f s).comp (measurable_id.add measurable_const)).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖resolvedDensity f s (x+τ)‖≤_;rw [Real.norm_of_nonneg (density_bound F _ _).1];exact (density_bound F _ _).2

theorem one_bin(f:ℝ→ℂ)(s τ:ℝ)(n:ℕ):
    (∫x in (centerTime n-τ)..(centerTime (n+1)-τ),resolvedDensity f s (x+τ))=‖latticePair f s n‖^2:=by
  have g:=gap_pos n
  have h:centerTime n-τ≤centerTime (n+1)-τ:=by unfold clockGap at g;linarith
  have e:(∫x in (centerTime n-τ)..(centerTime (n+1)-τ),resolvedDensity f s (x+τ))=
      ∫_x in (centerTime n-τ)..(centerTime (n+1)-τ),cellBorn f s n:=by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro x hx;dsimp only
    have h1:centerTime n≤x+τ:=by linarith only [hx.1]
    have h2:x+τ<centerTime (n+1):=by linarith only [hx.2]
    have low:log 4≤x+τ:=(first_le _).trans h1
    rw [resolvedDensity,if_pos low,(atCell_iff low).mpr ⟨h1,h2⟩]
  rw [e,intervalIntegral.integral_const,smul_eq_mul,cellBorn,show centerTime (n+1)-τ-(centerTime n-τ)=clockGap n by dsimp [clockGap];ring]
  field_simp [g.ne']

theorem sharp_measure {f:ℝ→ℂ}(F:ResolvedInput f){a b:ℝ}(hab:a≤b)(s τ:ℝ):
    sharpDetector f s τ a b=∫x in (upperCell τ a)..(upperCell τ b),resolvedDensity f s (x+τ):=by
  unfold sharpDetector upperCell
  have h:=intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n=>centerTime n-τ)
    (Nat.succ_le_succ (cells_mono (show a+τ≤b+τ by linarith only [hab]))) (fun n _=>interval_bound F s τ _ _)
  refine Eq.trans (Finset.sum_congr rfl fun n _=>(one_bin f s τ n).symm) ?_
  exact h

theorem sharp_window_limit {f:ℝ→ℂ}(F:ResolvedInput f){a b:ℝ}(hab:a≤b):
    Tendsto (fun τ:ℝ=>sharpDetector f τ τ a b) atTop
       (𝓝 (∫x in a..b,‖waveEnvelope (backwardData f) (-x)‖^2)) ∧
    Tendsto (fun τ:ℝ=>sharpDetector f (-τ) τ a b) atTop
       (𝓝 (∫x in a..b,‖waveEnvelope (forwardData f) x‖^2)):=by
  let M:=2*(packetCeiling f)^2
  let B(s τ u v:ℝ):=∫x in u..v,resolvedDensity f s (x+τ)
  have bound(s τ u v:ℝ):‖B s τ u v‖≤M*|v-u|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const;intro x _
    rw [Real.norm_of_nonneg (density_bound F _ _).1];exact (density_bound F _ _).2
  have e {s:ℝ→ℝ}{q:ℝ}(h:Tendsto (fun τ=>B (s τ) τ a b) atTop (𝓝 q)):
      Tendsto (fun τ=>sharpDetector f (s τ) τ a b) atTop (𝓝 q):=by
    have l:Tendsto (fun τ=>B (s τ) τ (upperCell τ a) a) atTop (𝓝 0):=by
      apply squeeze_zero_norm (fun τ=>bound _ _ _ _) _
      simpa using (((tendsto_const_nhds (x:=a)).sub (upper_limit a)).abs.const_mul M)
    have r:Tendsto (fun τ=>B (s τ) τ b (upperCell τ b)) atTop (𝓝 0):=by
      apply squeeze_zero_norm (fun τ=>bound _ _ _ _) _
      simpa using (((upper_limit b).sub_const b).abs.const_mul M)
    have H:=(l.add h).add r;rw [zero_add,add_zero] at H
    apply H.congr;intro τ;rw [sharp_measure F hab];dsimp [B]
    rw [intervalIntegral.integral_add_adjacent_intervals (interval_bound F _ _ _ _) (interval_bound F _ _ _ _),
        intervalIntegral.integral_add_adjacent_intervals (interval_bound F _ _ _ _) (interval_bound F _ _ _ _)]
  exact ⟨e (finite_band_distribution F a b).1,e (finite_band_distribution F a b).2⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.sharp_window_limit
