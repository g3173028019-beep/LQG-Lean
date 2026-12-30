import LQG.Phenomenology.SolvableClockWDWTravelingPackets
import LQG.Phenomenology.SolvableClockLogMesh

/-! # Local Born density in the moving log-volume detector
Follow arbitrary lattice samples with L_N = log(4N)→∞. Precisely on the
clock-scaled ray s=±(L_N−x), the probability divided by the actual
log-volume cell width has a nonzero profile when the corresponding
single-sheet wave has nonzero amplitude. This is about real lattice Born
readouts, not a claim inferred from a schematic effective bounce. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl Real Set Filter
open scoped Topology
noncomputable section

theorem scaled_sample {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):
    ‖(siteWeight n:ℂ)*(latticePair f s n-farPair f s n)‖≤
      (packetMoment f/(6*π))/(count n)^2:=by
  have hp:=LQG.Phenomenology.DensityWeyl.weight_pos n
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (sampled_error F s n) hp.le).trans_eq
  dsimp [rowScale];field_simp [hp.ne']

theorem actual_rays {ι:Type*}{l:Filter ι}{n:ι→ℕ}{x:ι→ℝ}{x₀:ℝ}
    (hn:Tendsto n l atTop)(hx:Tendsto x l (𝓝 x₀)){f:ℝ→ℂ}(F:ResolvedInput f):
    Tendsto (fun i=>(siteWeight (n i):ℂ)*latticePair f (centerTime (n i)-x i) (n i)) l
       (𝓝 (waveEnvelope (backwardData f) (-x₀))) ∧
    Tendsto (fun i=>(siteWeight (n i):ℂ)*latticePair f (-centerTime (n i)+x i) (n i)) l
       (𝓝 (waveEnvelope (forwardData f) x₀)):=by
  have w:=envelope_behaviour (profile_int F).1
  have v:=envelope_behaviour (profile_int F).2
  have t:=((center_infty.comp hn).const_mul_atTop (by norm_num:(0:ℝ)<2)).atTop_add hx.neg
  have nt:=tendsto_neg_atTop_atBot.comp t
  have u(s:ι→ℝ):Tendsto (fun i=>(siteWeight (n i):ℂ)*(latticePair f (s i) (n i)-farPair f (s i) (n i))) l (𝓝 0):=by
    apply squeeze_zero_norm (fun i=>scaled_sample F _ _) _
    exact ((tendsto_pow_atTop (by decide:2≠0)).comp (count_infty.comp hn)).const_div_atTop _
  constructor
  · have p:=(w.2.1.comp t).add (v.1.continuousAt.tendsto.comp hx.neg)
    rw [zero_add] at p
    have z:=(u (fun i=>centerTime (n i)-x i)).add p;rw [zero_add] at z
    apply z.congr;intro i;dsimp only [Function.comp_apply]
    have e:=traveling_identity F (centerTime (n i)-x i) (n i)
    rw [show centerTime (n i)-x i+centerTime (n i)=2*centerTime (n i)+ -x i by ring,
        show centerTime (n i)-x i-centerTime (n i)= -x i by ring] at e
    rw [←e];ring
  · have p:=(w.1.continuousAt.tendsto.comp hx).add (v.2.2.comp nt)
    rw [add_zero] at p
    have z:=(u (fun i=> -centerTime (n i)+x i)).add p;rw [zero_add] at z
    apply z.congr;intro i;dsimp only [Function.comp_apply]
    have A:-centerTime (n i)+x i+centerTime (n i)=x i:=by ring
    have B:-centerTime (n i)+x i-centerTime (n i)= -(2*centerTime (n i)+ -x i):=by ring
    have e:=traveling_identity F (-centerTime (n i)+x i) (n i)
    rw [A,B] at e;rw [←e];ring

def cellBorn(f:ℝ→ℂ)(s:ℝ)(n:ℕ):ℝ:=‖latticePair f s n‖^2/clockGap n

theorem born_density_rays {ι:Type*}{l:Filter ι}{n:ι→ℕ}{x:ι→ℝ}{x₀:ℝ}
    (hn:Tendsto n l atTop)(hx:Tendsto x l (𝓝 x₀)){f:ℝ→ℂ}(F:ResolvedInput f):
    Tendsto (fun i=>cellBorn f (centerTime (n i)-x i) (n i)) l
       (𝓝 (‖waveEnvelope (backwardData f) (-x₀)‖^2)) ∧
    Tendsto (fun i=>cellBorn f (-centerTime (n i)+x i) (n i)) l
       (𝓝 (‖waveEnvelope (forwardData f) x₀‖^2)):=by
  have R:=actual_rays hn hx F
  have D:=gap_normalized.comp hn
  have aux(s:ι→ℝ)(Y:ℂ)(h:Tendsto (fun i=>(siteWeight (n i):ℂ)*latticePair f (s i) (n i)) l (𝓝 Y)):
      Tendsto (fun i=>cellBorn f (s i) (n i)) l (𝓝 (‖Y‖^2)):=by
    have p:=(h.norm.pow 2).div D (by norm_num:(1:ℝ)≠0)
    rw [div_one] at p
    apply p.congr;intro i;dsimp only [Pi.div_apply,Function.comp_apply,cellBorn]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,count_weight]
    field_simp [(count_pos _).ne',(gap_pos _).ne']
  exact ⟨aux _ _ R.1,aux _ _ R.2⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.born_density_rays
