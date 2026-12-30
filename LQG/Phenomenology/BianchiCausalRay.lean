import LQG.Phenomenology.BianchiHorizonMemory

/-! # The integrated axial light distance is the true causal reach
In the diagonal Bianchi I line element ds²=−dt²+Σexp(2fᵢ)dxᵢ²,
a general causal curve cannot travel further along axis i than the
axis-parallel null ray. A finite-time sharp bound and its limiting
realizing ray identify the projected future light horizon. -/
namespace LQG.Phenomenology.AxisOptics
open Real Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators
noncomputable section

def causalSlice (f v:Fin 3→ℝ):Prop:=(∑i:Fin 3,(rexp (f i)*v i)^2)≤1
def lightDir (f:Fin 3→ℝ)(i j:Fin 3):ℝ:=if j=i then rexp (-f i) else 0
def nullTrack (f:Fin 3→ℝ→ℝ)(i:Fin 3)(t:ℝ)(s:ℝ):ℝ:=∫q in t..s,inverseScale (f i) q

theorem directional_speed {f v:Fin 3→ℝ}(hc:causalSlice f v)(i:Fin 3):|v i|≤rexp (-f i):=by
  have hq:(rexp (f i)*v i)^2≤1:=(single_le_sum (fun j (_:j∈(univ:Finset (Fin 3)))=>sq_nonneg (rexp (f j)*v j)) (mem_univ i)).trans hc
  have hx:|rexp (f i)*v i|≤1:=by nlinarith [sq_abs (rexp (f i)*v i),abs_nonneg (rexp (f i)*v i)]
  rw [abs_mul,abs_of_pos (exp_pos _)] at hx
  rw [Real.exp_neg,←one_div,le_div_iff₀ (exp_pos _)];linarith only [mul_comm |v i| (rexp (f i)) ▸ hx]

theorem axis_is_null (f:Fin 3→ℝ)(i:Fin 3):∑j:Fin 3,(rexp (f j)*lightDir f i j)^2=1:=by
  rw [Finset.sum_eq_single i]
  · simp [lightDir,Real.exp_neg,(exp_pos _).ne']
  · intro b _ hb;simp [lightDir,hb]
  · simp

theorem null_track_deriv (f:Fin 3→ℝ→ℝ)(hc:∀i,Continuous (f i))(i:Fin 3)(t s:ℝ):
    HasDerivAt (nullTrack f i t) (lightDir (fun j=>f j s) i i) s:=by
  simp only [lightDir,ite_true]
  have hv:Continuous (inverseScale (f i)):=Real.continuous_exp.comp (hc i).neg
  exact intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _) hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt

theorem finite_reach (f x v:Fin 3→ℝ→ℝ)(hc:∀i,Continuous (f i))(hv:∀i,Continuous (v i))
    {a b:ℝ}(hab:a≤b)(i:Fin 3)(dx:∀t,HasDerivAt (x i) (v i t) t)
    (causal:∀t∈Icc a b,causalSlice (fun j=>f j t) (fun j=>v j t)):
    |x i b-x i a|≤nullTrack f i a b:=by
  have hi:Continuous (inverseScale (f i)):=Real.continuous_exp.comp (hc i).neg
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dx t) ((hv i).intervalIntegrable ..),abs_le]
  constructor
  · unfold nullTrack;rw [←intervalIntegral.integral_neg];apply intervalIntegral.integral_mono_on hab (hi.neg.intervalIntegrable ..) ((hv i).intervalIntegrable ..)
    intro t ht;exact (abs_le.mp (directional_speed (causal t ht) i)).1
  · apply intervalIntegral.integral_mono_on hab ((hv i).intervalIntegrable ..) (hi.intervalIntegrable ..)
    intro t ht;exact (abs_le.mp (directional_speed (causal t ht) i)).2

theorem sharp_future_reach (f:Fin 3→ℝ→ℝ)(i:Fin 3)(t:ℝ)(hi:IntegrableOn (inverseScale (f i)) (Ioi t)):
    (∀s≥t,nullTrack f i t s≤lightTail (f i) t) ∧ Tendsto (nullTrack f i t) atTop (𝓝 (lightTail (f i) t)):=by
  constructor
  · intro s hs;unfold nullTrack lightTail;rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_mono_set hi (by filter_upwards [] with k;exact (exp_pos _).le) (Eventually.of_forall (fun k hk=>hk.1))
  · exact intervalIntegral_tendsto_integral_Ioi t hi tendsto_id

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.finite_reach
#print axioms LQG.Phenomenology.AxisOptics.sharp_future_reach
