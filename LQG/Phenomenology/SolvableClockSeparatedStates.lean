import LQG.Phenomenology.SolvableClockDensityPeak

/-! # A pure physical preparation made of widely time-separated volume kets
These are coherent amplitudes, not a classical mixture. Their norm is
not assigned to √M: the off-diagonal Gram entries are actual earlier
and later first-volume return amplitudes, which vanish upon separation. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity
open Complex Real Filter Finset
open scoped Topology ENNReal InnerProductSpace
noncomputable section

/-- Physical clock composition, from the spectral multiplier exp(isk).
No conditions on the density profiles of coherent sums. -/
def ClockGroup (V:PhysicalClock):Prop:=∀s t f,V.evolve s (V.evolve t f)=V.evolve (s+t) f

theorem clock_identity {V:PhysicalClock}(h:ClockGroup V)(f:Hilb):V.evolve 0 f=f:=by
  apply (V.evolve 0).injective;simpa only [zero_add] using h 0 0 f

theorem initial_unit (j:ℕ):‖eye j‖=1:=by rw [eye,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),norm_one]

theorem actual_gram {V:PhysicalClock}(h:ClockGroup V)(a b:ℝ):
    inner ℂ (V.evolve a (eye 0)) (V.evolve b (eye 0))=transition 0 0 (b-a):=by
  have H:V.evolve a (V.evolve (b-a) (eye 0))=V.evolve b (eye 0):=by rw [h];congr 1;ring
  rw [←H,(V.evolve a).inner_map_map]
  have e (f:Hilb):inner ℂ (eye 0) f=f 0:=by rw [eye,lp.inner_single_left,RCLike.inner_apply];simp
  rw [e,V.matrix]

def separated (V:PhysicalClock)(M:ℕ)(T:ℝ):Hilb:=∑j∈range M,V.evolve ((j:ℝ)*T) (eye 0)

private theorem overlap_limit {V:PhysicalClock}(h:ClockGroup V)(i j:ℕ):
    Tendsto (fun T:ℝ=>inner ℂ (V.evolve ((i:ℝ)*T) (eye 0)) (V.evolve ((j:ℝ)*T) (eye 0))) atTop (𝓝 (if i=j then 1 else 0)):=by
  by_cases he:i=j
  · subst j
    have hh (t:ℝ):inner ℂ (V.evolve t (eye 0)) (V.evolve t (eye 0))=1:=by rw [inner_self_eq_norm_sq_to_K,(V.evolve _).norm_map,initial_unit];norm_num
    simp only [hh,ite_true,eq_self];exact tendsto_const_nhds
  · simp only [ite_eq_right he,actual_gram h,←sub_mul]
    have hd:(j:ℝ)≠(i:ℝ):=by exact_mod_cast (Ne.symm he)
    rcases lt_or_gt_of_ne hd with hn|hp
    · exact (individual_decay 0 0).2.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hn)).2 tendsto_id)
    · exact (individual_decay 0 0).1.comp ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hp)).2 tendsto_id)

theorem separated_norm {V:PhysicalClock}(h:ClockGroup V)(M:ℕ):
    Tendsto (fun T=>‖separated V M T‖^2) atTop (𝓝 (M:ℝ)):=by
  have H:=tendsto_finsetSum (range M) (fun i _=>tendsto_finsetSum (range M) (fun j _=>overlap_limit h i j))
  have hh: (∑i∈range M,∑j∈range M,(if i=j then (1:ℂ) else 0))=(M:ℂ):=by
    calc _=∑i∈range M,(1:ℂ):=sum_congr rfl (fun i hi=>by simp [Finset.mem_range.mp hi])
         _=_:=by simp
  rw [hh] at H
  have hp:=(Complex.continuous_re.continuousAt (x:=(M:ℂ))).tendsto.comp H
  rw [Complex.natCast_re] at hp
  apply hp.congr;intro T
  change (∑i∈range M,∑j∈range M,inner ℂ (V.evolve ((i:ℝ)*T) (eye 0)) (V.evolve ((j:ℝ)*T) (eye 0))).re=_
  rw [separated,←inner_self_eq_norm_sq (𝕜:=ℂ),sum_inner];simp_rw [inner_sum];rfl

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.separated_norm
