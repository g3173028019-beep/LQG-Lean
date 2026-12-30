import LQG.Phenomenology.SolvableClockWDWConservedFlux

/-! # A test core dense in the original physical Hilbert space
Cut amplitude and frequency together. No exponential moment of a general
state is required and no new boundary condition at the WDW endpoint is imposed. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Dirichlet Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def coreCut(g:Spe)(n:ℕ):Set ℝ:=Icc (-(n:ℝ)) n ∩ {k:ℝ|‖g k‖≤n}
def cutPacket(g:Spe)(n:ℕ):ℝ→ℂ:=(coreCut g n).indicator g

theorem cut_meas(g:Spe)(n:ℕ):MeasurableSet (coreCut g n):=
  measurableSet_Icc.inter (measurableSet_le (Lp.stronglyMeasurable g).measurable.norm measurable_const)
theorem cut_packet_meas(g:Spe)(n:ℕ):Measurable (cutPacket g n):=(Lp.stronglyMeasurable g).measurable.indicator (cut_meas g n)

theorem cut_resolved(g:Spe)(n:ℕ):ResolvedInput (cutPacket g n):=by
  have p:MemLp (cutPacket g n) 2 physicalMeasure:=(Lp.memLp g).indicator (cut_meas g n).nullMeasurableSet
  have int(d:ℕ):Integrable (fun k:ℝ=>k^d*‖cutPacket g n k‖) positiveAxis:=by
    let S:=Icc (-(n:ℝ)) (n:ℝ)
    have b:Integrable (S.indicator fun _=>(n:ℝ)^d*(n:ℝ)) volume:=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
    apply b.restrict.mono' (((measurable_id.pow_const d).mul (cut_packet_meas g n).norm).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    change ‖k^d*‖cutPacket g n k‖‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hk.le _) (norm_nonneg _))]
    by_cases hs:k∈S
    · rw [indicator_of_mem hs]
      by_cases hc:k∈coreCut g n
      · rw [cutPacket,indicator_of_mem hc]
        exact mul_le_mul (pow_le_pow_left₀ hk.le hs.2 _) hc.2 (norm_nonneg _) (by positivity)
      · rw [cutPacket,indicator_of_notMem hc,norm_zero,mul_zero];positivity
    · have hc:k∉coreCut g n:=fun h=>hs h.1
      simp [hs,cutPacket,hc]
  exact ⟨p,(cut_packet_meas g n).aestronglyMeasurable,by simpa using int 1,int 2⟩

theorem resolved_dense (g:Spe):
    Tendsto (fun n:ℕ=>‖(cut_resolved g n).physical.toLp (cutPacket g n)-g‖) atTop (𝓝 0):=by
  let err(n:ℕ)(k:ℝ):ℝ:=‖cutPacket g n k-g k‖^2
  have e:Integrable (fun k:ℝ=>‖g k‖^2) physicalMeasure:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have H:=tendsto_integral_of_dominated_convergence (F:=err) (f:=fun _:ℝ=> (0:ℝ)) (fun k=>‖g k‖^2)
    (fun n=>((((cut_packet_meas g n).sub (Lp.stronglyMeasurable g).measurable).norm.pow_const 2).aestronglyMeasurable)) e
    (fun n=>Eventually.of_forall fun k=>by
      by_cases h:k∈coreCut g n <;> simp [err,cutPacket,h,Real.norm_of_nonneg (sq_nonneg _)] )
    (Eventually.of_forall fun k=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max |k| ‖g k‖)] with n hn
      have h1:|k|≤(n:ℝ):=(le_max_left _ _).trans hn
      have h2:‖g k‖≤(n:ℝ):=(le_max_right _ _).trans hn
      have h:k∈coreCut g n:=⟨abs_le.mp h1,h2⟩
      simp [err,cutPacket,h])
  rw [integral_zero] at H
  have hI(n:ℕ):(∫k,err n k ∂physicalMeasure)=‖(cut_resolved g n).physical.toLp (cutPacket g n)-g‖^2:=by
    rw [←hilbert_mass];apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((cut_resolved g n).physical.toLp (cutPacket g n)) g,(cut_resolved g n).physical.coeFn_toLp] with k hx hy
    change ‖cutPacket g n k-g k‖^2=_
    rw [hx];change _=‖(cut_resolved g n).physical.toLp (cutPacket g n) k-g k‖^2;rw [hy]
  have v:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa [Function.comp_def,hI,Real.sqrt_sq (norm_nonneg _)] using v

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.resolved_dense
