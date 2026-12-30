import LQG.Phenomenology.ShellDustSpeed
import LQG.Phenomenology.DivergingPhysicalClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proper-time clock for the expanding conserved dust junction
Use ℓ=log(x/R). The clipping below regularizes the unphysical past of
a late-time clock: for ℓ≥1 neither the integrand nor its elapsed times
are modified. Strictly positive derivative and unbounded future range
give the expanding proper-time parametrization; the comparison clock
is e^(3ℓ/2)/√ℓ. -/
namespace LQG.Phenomenology.ShellJunction
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def clockIntegrand (M R C l:ℝ):ℝ:=R*exp (max l 1)/dustSpeed M R C (exp (max l 1))
def elapsed (M R C l:ℝ):ℝ:=∫ t in (1:ℝ)..l,clockIntegrand M R C t
def clockModel (l:ℝ):ℝ:=exp ((3/2)*l)/sqrt l
def clockModelRate (l:ℝ):ℝ:=clockModel l*(3/2-1/(2*l))

theorem integrand_continuous {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):Continuous (clockIntegrand M R C):=by
  apply continuous_iff_continuousAt.mpr;intro l
  have hep:1<exp (max l 1):=one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) (le_max_right ..))
  have hed:ContinuousAt (fun t:ℝ=>exp (max t 1)) l:=by fun_prop
  have hd:ContinuousAt (fun t:ℝ=>dustSpeed M R C (exp (max t 1))) l:=
    (speed_continuous (M:=M) (C:=C) hR hep).tendsto.comp hed.tendsto
  exact (hed.const_mul R).div hd (positive_speed_junction hR hm hC hep).1.ne' 

theorem elapsed_deriv {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C)(l:ℝ):
    HasDerivAt (elapsed M R C) (clockIntegrand M R C l) l:=by
  have hc:=integrand_continuous hR hm hC
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem elapsed_strictMono {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):StrictMono (elapsed M R C):=by
  apply strictMono_of_deriv_pos;intro l;rw [(elapsed_deriv hR hm hC l).deriv]
  have hp:1<exp (max l 1):=one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) (le_max_right ..))
  exact div_pos (mul_pos hR (exp_pos _)) (positive_speed_junction hR hm hC hp).1

theorem model_derivative {l:ℝ}(hl:0<l):HasDerivAt clockModel (clockModelRate l) l:=by
  have hs:0<sqrt l:=sqrt_pos.mpr hl
  have ha:=(((hasDerivAt_id l).const_mul (3/2:ℝ)).exp).div ((hasDerivAt_id l).sqrt hl.ne') hs.ne'
  convert ha using 1 <;> try rfl
  dsimp [clockModelRate,clockModel]
  rw [Real.sq_sqrt hl.le]
  field_simp [hl.ne',hs.ne'];ring_nf;rw [sq_sqrt hl.le]

theorem model_unbounded:Tendsto clockModel atTop atTop:=by
  change Tendsto (fun l:ℝ=>exp ((3/2)*l)/sqrt l) atTop atTop
  simpa only [sqrt_eq_rpow] using tendsto_exp_mul_div_rpow_atTop (1/2) (3/2) (by norm_num)

theorem diverging_future {f g F G:ℝ→ℝ}{m:ℝ}
    (hf:∀t,HasDerivAt f (F t) t)(hg:∀ᶠ t in atTop,HasDerivAt g (G t) t)
    (hG:∀ᶠ t in atTop,G t≠0)(hgInf:Tendsto g atTop atTop)
    (hr:Tendsto (fun t=>F t/G t) atTop (𝓝 m)):
    Tendsto (fun t=>f t/g t) atTop (𝓝 m):=by
  have hb:Tendsto (fun t:ℝ=>-t) atBot atTop:=tendsto_neg_atBot_atTop
  have ht:Tendsto (fun t:ℝ=>-t) atTop atBot:=tendsto_neg_atTop_atBot
  have hF (t:ℝ):HasDerivAt (fun x=>f (-x)) (-F (-t)) t:=by simpa [Function.comp_def] using (hf (-t)).comp t (hasDerivAt_id t).neg
  have hH:∀ᶠ t in atBot,HasDerivAt (fun x=>g (-x)) (-G (-t)) t:=by
    filter_upwards [hb.eventually hg] with t h;simpa [Function.comp_def] using h.comp t (hasDerivAt_id t).neg
  have hR:Tendsto (fun t:ℝ=>-F (-t)/ -G (-t)) atBot (𝓝 m):=by simpa only [neg_div_neg_eq,Function.comp_def] using hr.comp hb
  have hh:=LQG.Phenomenology.VolumeClock.diverging_past hF hH (by simpa using hb.eventually hG) (hgInf.comp hb) hR
  simpa [Function.comp_def] using hh.comp ht

theorem basic_clock_ratio (M R C:ℝ)(hR:0<R)(hm:R<M)(hC:0≤C):
    Tendsto (fun l:ℝ=>elapsed M R C l/clockModel l) atTop (𝓝 (2*R/3)):=by
  have hvel: Tendsto (fun l:ℝ=>dustSpeed M R C (exp l)*sqrt (exp l/l)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (dust_speed_equivalent M R C hR).comp Real.tendsto_exp_atTop
  have hsmall:Tendsto (fun l:ℝ=>1/(2*l)) atTop (𝓝 0):= tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hrate:=hvel.mul (hsmall.const_sub (3/2:ℝ))
  simp only [sub_zero,one_mul] at hrate
  have htemp:=(tendsto_const_nhds (x:=R)).div hrate (by norm_num)
  have hg:∀ᶠ l in atTop,clockModelRate l≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
    have hl0:0<l:=by linarith
    have h:1/(2*l)<1:=(div_lt_one (by positivity)).mpr (by linarith)
    unfold clockModelRate clockModel;exact mul_ne_zero (div_pos (exp_pos _) (sqrt_pos.mpr hl0)).ne' (ne_of_gt (by linarith))
  apply diverging_future (elapsed_deriv hR hm hC) _ hg model_unbounded
  · have hgoal:Tendsto (fun l:ℝ=>clockIntegrand M R C l/clockModelRate l) atTop (𝓝 (R/(3/2))) := by
      apply htemp.congr'
      filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
      have hl0:0<l:=by linarith
      have he:exp ((3/2)*l)=exp l*exp (l/2):=by rw [←exp_add];congr 1;ring
      have hs:sqrt (exp l)=exp (l/2):=by
        apply (Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).mpr
        rw [sq,←exp_add];congr 1;ring
      change R/(dustSpeed M R C (exp l)*sqrt (exp l/l)*(3/2-1/(2*l)))=clockIntegrand M R C l/clockModelRate l
      unfold clockIntegrand clockModelRate clockModel;rw [max_eq_left hl.le,he,Real.sqrt_div (exp_pos _).le,hs]
      field_simp
    convert hgoal using 2;ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl;exact model_derivative hl

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.basic_clock_ratio
