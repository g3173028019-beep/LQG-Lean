import LQG.Phenomenology.SolvableClockWDWRadiationTightness

/-! # Faithful fixed-coordinate realization of a moving lattice wave
The constant complex amplitude in a logarithmic cell is the true lattice
amplitude divided by the square root of its actual width. This is an
exact linear isometry for each shift, not an interpolation with lost norm. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.QuantumDensity Real Set MeasureTheory Filter
noncomputable section
abbrev RadiationSpace:=Lp ℂ 2 (volume:Measure ℝ)
def logCell(τ:ℝ)(n:ℕ):Set ℝ:=Ico (centerTime n-τ) (centerTime (n+1)-τ)
def fiberWave(τ:ℝ)(v:Hilb)(x:ℝ):ℂ:=if log 4≤x+τ then v (atCell (x+τ))/(sqrt (clockGap (atCell (x+τ))):ℂ) else 0
def cellPower(τ:ℝ)(v:Hilb)(n:ℕ):ℝ→ℝ:=(logCell τ n).indicator (fun _=>‖v n‖^2/clockGap n)

theorem fiber_meas(τ:ℝ)(v:Hilb):Measurable (fiberWave τ v):=by
  unfold fiberWave;apply Measurable.ite (measurableSet_le measurable_const (measurable_id.add measurable_const)) _ measurable_const
  exact (measurable_of_countable (fun n:ℕ=>v n/(sqrt (clockGap n):ℂ))).comp (cellIndex_meas.comp (measurable_id.add measurable_const))

theorem logCell_iff {τ x:ℝ}{n:ℕ}:x∈logCell τ n ↔ log 4≤x+τ ∧ atCell (x+τ)=n:=by
  constructor
  · intro h;have h1:centerTime n≤x+τ:=by linarith only [h.1]
    have h2:x+τ<centerTime (n+1):=by linarith only [h.2]
    have lo:log 4≤x+τ:=(first_le n).trans h1
    exact ⟨lo,(atCell_iff lo).mpr ⟨h1,h2⟩⟩
  · rintro ⟨h,hn⟩
    have q:=(atCell_iff h).mp hn;exact ⟨by linarith only [q.1],by linarith only [q.2]⟩

theorem fiber_power(τ:ℝ)(v:Hilb)(x:ℝ):‖fiberWave τ v x‖^2=∑'n:ℕ,cellPower τ v n x:=by
  by_cases h:log 4≤x+τ
  · let j:=atCell (x+τ)
    rw [tsum_eq_single j (fun n hn=>by
      have e:x∉logCell τ n:=fun q=>hn ((logCell_iff.mp q).2.symm)
      simp [cellPower,e])]
    rw [fiberWave,if_pos h,cellPower,indicator_of_mem (logCell_iff.mpr ⟨h,rfl⟩),norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),Real.sq_sqrt (gap_pos _).le]
  · have z(n:ℕ):x∉logCell τ n:=fun q=>h (logCell_iff.mp q).1
    simp [fiberWave,h,cellPower,z]

theorem fiber_total(τ:ℝ)(v:Hilb):(∫x:ℝ,‖fiberWave τ v x‖^2)=‖v‖^2:=by
  have I(n:ℕ):Integrable (cellPower τ v n):=(integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (measure_mono (Ico_subset_Icc_self) |>.trans_lt isCompact_Icc.measure_lt_top).ne)
  have E(n:ℕ):(∫x,cellPower τ v n x)=‖v n‖^2:=by
    rw [cellPower,logCell,integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le (by
      have z:=gap_pos n;unfold clockGap at z;linarith),smul_eq_mul,
      show centerTime (n+1)-τ-(centerTime n-τ)=clockGap n by unfold clockGap;ring]
    field_simp [(gap_pos n).ne']
  have B(n:ℕ)(x:ℝ):0≤cellPower τ v n x:=indicator_nonneg (fun _ _=>div_nonneg (sq_nonneg _) (gap_pos _).le) _
  have A:Summable (fun n:ℕ=>∫x,‖cellPower τ v n x‖):=by
    simp_rw [Real.norm_of_nonneg (B _ _),E,←mag_norm];exact hilb_summable v
  simp_rw [fiber_power];rw [←integral_tsum_of_summable_integral_norm I A,hilb_norm];simp_rw [E,mag_norm]

theorem fiber_mem(τ:ℝ)(v:Hilb):MemLp (fiberWave τ v) 2 volume:=by
  apply (memLp_two_iff_integrable_sq_norm (fiber_meas τ v).aestronglyMeasurable).mpr
  by_cases h:v=0
  · subst v;simp [fiberWave]
  · exact Integrable.of_integral_ne_zero (by rw [fiber_total];positivity [norm_pos_iff.mpr h])

def interpolate(τ:ℝ):Hilb→ₗᵢ[ℂ]RadiationSpace where
  toFun v:=(fiber_mem τ v).toLp _
  map_add' v w:=by
    apply Lp.ext;filter_upwards [(fiber_mem τ (v+w)).coeFn_toLp,Lp.coeFn_add ((fiber_mem τ v).toLp _) ((fiber_mem τ w).toLp _),(fiber_mem τ v).coeFn_toLp,(fiber_mem τ w).coeFn_toLp] with x hvw hadd hv hw
    rw [hvw,hadd];change _=(fiber_mem τ v).toLp _ x+(fiber_mem τ w).toLp _ x;rw [hv,hw];unfold fiberWave;split_ifs <;> simp [add_div]
  map_smul' c v:=by
    apply Lp.ext;filter_upwards [(fiber_mem τ (c•v)).coeFn_toLp,Lp.coeFn_smul c ((fiber_mem τ v).toLp _),(fiber_mem τ v).coeFn_toLp] with x hvv hsm hv
    change (fiber_mem τ (c•v)).toLp _ x=(c•(fiber_mem τ v).toLp _) x
    rw [hvv,hsm];change _=c*(fiber_mem τ v).toLp _ x;rw [hv];unfold fiberWave;split_ifs <;> simp [mul_div_assoc]
  norm_map' v:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←hilbert_mass,←fiber_total τ v];apply integral_congr_ae
    filter_upwards [(fiber_mem τ v).coeFn_toLp] with x h;exact congrArg (fun z:ℂ=>‖z‖^2) h

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.interpolate
