import LQG.Phenomenology.QuantumDensityFluxLaw
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Complex critical logarithm of the spectral probability density
The harmonic subtraction is uniformly summable on the *closed* disk,
so the real-axis critical law persists on the physical unit circle.
The resulting absorptive density vanishes logarithmically at its
thresholds, in contrast with both an arcsine singularity and a simple
power-law band edge. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityThreshold LQG.Phenomenology.DensityInversion
open Complex Real Filter Set
open scoped Topology
noncomputable section

def remTerm (w:ℂ):ℂ:=∑'k:ℕ,(remainder k:ℂ)*w^(k+1)
def radialLog (w:ℂ):ℝ:= -Real.log ‖1-w‖

theorem rem_bound (k:ℕ){w:ℂ}(hw:‖w‖≤1):‖(remainder k:ℂ)*w^(k+1)‖≤remainder k:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (remainder_range k).1,norm_pow]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (remainder_range k).1

theorem rem_continuous:ContinuousOn remTerm {z:ℂ|‖z‖≤1}:=by
  unfold remTerm;apply continuousOn_tsum _ remainder_sum
  · intro k z hz;exact rem_bound k hz
  · intro k;fun_prop

theorem rem_norm {w:ℂ}(hw:‖w‖≤1):‖remTerm w‖≤∑'k:ℕ,remainder k:=by
  have hs:=remainder_sum.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>rem_bound k hw)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_mono remainder_sum (fun k=>rem_bound k hw))

theorem complex_log_disk {w:ℂ}(hw:‖w‖<1):
    boundaryF 0 w=1-(1/(π:ℂ))*Complex.log (1-w)-remTerm w:=by
  have hl:=(Complex.hasSum_taylorSeries_neg_log' hw).mul_left (1/(π:ℂ))
  have hr:=(remainder_sum.of_norm_bounded (fun k=>rem_bound k hw.le)).hasSum
  have hs:HasSum (fun k:ℕ=>coeff 0 (k+1)*w^(k+1)) ((1/(π:ℂ))*(-Complex.log (1-w))-remTerm w):=by
    convert hl.sub hr using 1 <;> try rfl
    funext k;unfold coeff remainder;push_cast;simp only [zero_add];ring
  rw [boundaryF_disk 0 hw,expansion]
  rw [(series_sum 0 0 hw).tsum_eq_zero_add]
  simp only [pow_zero,mul_one,add_zero]
  rw [hs.tsum_eq];norm_num [coeff,wallis,Nat.centralBinom];ring

theorem complex_log_closed {w:ℂ}(hw:‖w‖≤1)(hreal:w.re<1):
    boundaryF 0 w=1-(1/(π:ℂ))*Complex.log (1-w)-remTerm w:=by
  obtain ⟨hr,hin⟩:=radial hw
  have ht:=hr.mono_right nhdsWithin_le_nhds
  have hne:1-w≠0:=fun he=>(lt_irrefl (1:ℝ)) (by rwa [←sub_eq_zero.mp he,Complex.one_re] at hreal)
  have hsub:=(tendsto_const_nhds (x:=(1:ℂ))).sub ht
  have hF:=((boundary_continuous 0 w hw).tendsto.comp hr).div hsub hne
  have hlog:= (continuousAt_clog (Or.inl (show 0<(1-w).re by simp;linarith))).tendsto.comp hsub
  have hh:=((tendsto_const_nhds (x:=(1:ℂ))).sub (hlog.const_mul (1/(π:ℂ)))).sub ((rem_continuous w hw).tendsto.comp hr)
  apply tendsto_nhds_unique_of_eventuallyEq hF hh
  filter_upwards [hin] with r hh;exact complex_log_disk hh

theorem F_log_bound {w:ℂ}(hw:‖w‖≤1)(hr:w.re<1)(hlog:0≤radialLog w):
    |‖boundaryF 0 w‖-radialLog w/π|≤2+∑'k:ℕ,remainder k:=by
  let L:=radialLog w
  have hp:0<π:=pi_pos
  have he:boundaryF 0 w-((L/π:ℝ):ℂ)=1-remTerm w-(1/(π:ℂ))*(Complex.arg (1-w):ℂ)*I:=by
    rw [complex_log_closed hw hr,Complex.log];unfold L radialLog;push_cast;ring
  have harg:|Complex.arg (1-w)|≤π:=abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have hb:‖(1/(π:ℂ))*(Complex.arg (1-w):ℂ)*I‖≤1:=by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,Real.norm_eq_abs]
    have h:=mul_le_mul_of_nonneg_left harg (one_div_nonneg.mpr hp.le)
    simpa [hp.ne'] using h
  have h:=abs_norm_sub_norm_le (boundaryF 0 w) (((L/π:ℝ):ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hlog hp.le),he] at h
  have h₁:=norm_sub_le (1:ℂ) (remTerm w);rw [norm_one] at h₁
  have h₂:=norm_sub_le (1-remTerm w) ((1/(π:ℂ))*(Complex.arg (1-w):ℂ)*I)
  calc _≤_:=h
       _≤_:=by linarith [rem_norm hw]

theorem threshold_denominator {ι:Type*}{l:Filter ι}{w:ι→ℂ}
    (hw:∀ᶠt in l,‖w t‖≤1 ∧ (w t).re<1)
    (hL:Tendsto (fun t=>radialLog (w t)) l atTop):
    Tendsto (fun t=>‖boundaryF 0 (w t)‖/radialLog (w t)) l (𝓝 (1/π)):=by
  have hb:∀ᶠt in l, |‖boundaryF 0 (w t)‖-radialLog (w t)/π|≤ 2+∑'k:ℕ,remainder k:=by
    filter_upwards [hw,hL.eventually_gt_atTop 0] with t h hi;exact F_log_bound h.1 h.2 hi.le
  have h:=tendsto_bdd_div_atTop_nhds_zero (hb.mono (fun _ h=>(abs_le.mp h).1)) (hb.mono (fun _ h=>(abs_le.mp h).2)) hL
  have h':=h.add (tendsto_const_nhds (x:=1/π));rw [zero_add] at h'
  apply h'.congr';filter_upwards [hL.eventually_gt_atTop 0] with t ht
  change (‖boundaryF 0 (w t)‖-radialLog (w t)/π)/radialLog (w t)+1/π=_
  field_simp [ht.ne',pi_pos.ne'] <;> ring

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.threshold_denominator
