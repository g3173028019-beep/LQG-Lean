import LQG.Phenomenology.ThiemannVolumeEdgeSignal
import LQG.Phenomenology.ThiemannVolumeGREnd

/-! # Every-clock first-moment obstruction for one physical preparation
At the GR end, two spatial rays isolate independent edges of the
actual (1,2] preparation. The nonzero edge size cannot disappear as
the scalar clock phase varies. This complements, rather than assumes,
the geometrically distinct finite-holonomy wall test. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Filter Set Complex
open scoped Topology ComplexConjugate
noncomputable section

def rayComb(d:ℝ)(n:ℕ):ℝ:=(n:ℝ)*(2*Real.pi)+d
theorem comb_late(d:ℝ):Tendsto (rayComb d) atTop atTop:=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
theorem comb_phase(d:ℝ)(n:ℕ):trClock (rayComb d n) 1=trClock d 1:=by
  simp only [trClock,rayComb,mul_one,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,add_mul,Complex.exp_add]
  rw [mul_assoc (n:ℂ) (2*(Real.pi:ℂ)) I,Complex.exp_nat_mul_two_pi_mul_I,one_mul]
theorem double_phase(t:ℝ):trClock t 2=(trClock t 1)^2:=by
  unfold trClock;rw [mul_one,←Complex.exp_natCast_mul];congr 1;push_cast;ring
theorem neg_phase(t:ℝ):trClock (-t) 1=star (trClock t 1):=by
  change trClock (-t) 1=conj (trClock t 1)
  simp only [trClock,mul_one,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]
theorem signal_at_phase (b s t:ℝ){z:ℂ}(h:trClock t 1=z):
    grSignal b s t=(z^2*edgeWeight b s true 2-z*edgeWeight b s true 1)-
      ((star z)^2*edgeWeight b s false 2-star z*edgeWeight b s false 1):=by
  simp only [grSignal,edgeTerm,double_phase,neg_phase,h]

theorem signal_zero_ray (b s:ℝ)(n:ℕ):
    grSignal b s (rayComb 0 n)=I*(edgeB b s 2-edgeB b s 1):=by
  rw [signal_at_phase b s _ ((comb_phase 0 n).trans (by simp [trClock]:trClock 0 1=1))]
  simp [edgeWeight];ring
theorem signal_quarter_ray {b:ℝ}(s:ℝ)(v:Real.sin b=0)(n:ℕ):
    grSignal b s (rayComb (Real.pi/2) n)= -I*edgeA b s 1:=by
  have h:trClock (Real.pi/2) 1=I:=by simp [trClock,Complex.exp_pi_div_two_mul_I]
  rw [signal_at_phase b s _ ((comb_phase _ n).trans h)]
  simp [edgeWeight,edgeB,v,Complex.I_sq];ring

theorem unequal_B_edges {b:ℝ}(s:ℝ)(v:Real.sin b≠0):edgeB b s 2≠edgeB b s 1:=by
  intro e
  have q:=congrArg norm e
  simp only [edgeB,norm_div,norm_mul,trClock_unit,mul_one,Complex.norm_real,Real.norm_eq_abs] at q
  norm_num at q
  have h:=abs_pos.mpr v;linarith
theorem A_edge_nz {b:ℝ}(s:ℝ)(v:Real.sin b=0):edgeA b s 1≠0:=by
  have p:=Real.sin_sq_add_cos_sq b
  rw [v] at p
  have u:Real.cos b≠0:=by intro z;rw [z] at p;norm_num at p
  apply div_ne_zero
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr u) (Complex.exp_ne_zero _)
  · simp [Complex.ofReal_ne_zero.mpr (bar_pos zero_lt_one).ne']

theorem sharp_signal_not_zero (b s:ℝ):¬Tendsto (grSignal b s) atTop (𝓝 0):=by
  intro H
  by_cases v:Real.sin b=0
  · have Q: Tendsto (fun _n:ℕ=> -I*edgeA b s 1) atTop (𝓝 0):=(H.comp (comb_late (Real.pi/2))).congr (signal_quarter_ray s v)
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (A_edge_nz s v) (tendsto_nhds_unique tendsto_const_nhds Q)
  · have P: Tendsto (fun _n:ℕ=>I*(edgeB b s 2-edgeB b s 1)) atTop (𝓝 0):=(H.comp (comb_late 0)).congr (signal_zero_ray b s)
    exact mul_ne_zero I_ne_zero (sub_ne_zero.mpr (unequal_B_edges s v)) (tendsto_nhds_unique tendsto_const_nhds P)

theorem physical_band_every_clock (M:Model)(b s:ℝ):
    ¬volumeMeanFinite (actualTape (globalField M b s)):=by
  intro h
  obtain ⟨c,C⟩:=finite_gr_limit M b s h
  have c0:c=0:=by
    have a:=C 0;simp only [pow_zero,one_mul] at a
    have d:=((outer_decay b s).sub a)
    simpa using d
  have V:=C 1;rw [c0] at V;simp only [pow_one,sub_zero] at V
  have X:=V.mul_const I
  have A:=gr_asymptotic b s
  apply sharp_signal_not_zero b s
  convert X.sub A using 1 <;> first | (funext t;ring) | ring

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.physical_band_every_clock
