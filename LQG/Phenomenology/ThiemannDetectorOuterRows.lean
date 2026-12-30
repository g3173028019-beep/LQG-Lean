import LQG.Phenomenology.ThiemannDetectorJacobian
import LQG.Phenomenology.ThiemannVolumeGlobalField

/-! # Oscillatory outer-volume rows in physical dk
The actual pullback of a volume character has a vanishing endpoint, an
integrable derivative and an exponentially decaying infinite end. This
gives a 1/|k| improvement, *not* just bounded generalized modes. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW MeasureTheory Real Set Filter Complex
open scoped Topology
noncomputable section

def halfWave(f:ℝ→ℝ)(k:ℝ):ℂ:=∫t in Ioi (0:ℝ), trClock k t*(f t:ℂ)
def expBound(f:ℝ→ℝ)(A:ℝ):Prop:=∀t,0≤t→|f t|≤A*Real.exp (-t)

theorem envelope_int {f:ℝ→ℝ}{A:ℝ}(c:Continuous f)(h:expBound f A)(k:ℝ):
    IntegrableOn (fun t:ℝ=>trClock k t*(f t:ℂ)) (Ioi 0):=by
  have H:IntegrableOn (fun t:ℝ=>A*Real.exp (-t)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul A
  have C:Continuous (fun t:ℝ=>trClock k t*(f t:ℂ)):=by unfold trClock;fun_prop
  apply H.mono' C.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [norm_mul,trClock_unit,one_mul,Complex.norm_real,Real.norm_eq_abs];exact h t (le_of_lt ht)

theorem halfWave_cap {f:ℝ→ℝ}{A:ℝ}(h:expBound f A)(k:ℝ):‖halfWave f k‖≤A:=by
  unfold halfWave;apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫t in Ioi (0:ℝ),A*Real.exp (-t):=by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((integrableOn_exp_neg_Ioi 0).const_mul A)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      rw [norm_mul,trClock_unit,one_mul,Complex.norm_real,Real.norm_eq_abs];exact h t (le_of_lt ht)
    _=A:=by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem ray_integration {f g:ℝ→ℝ}{A B:ℝ}(dg:∀t,HasDerivAt f (g t) t)(cg:Continuous g)
    (h:expBound f A)(j:expBound g B)(f0:f 0=0)(k:ℝ):
    (k:ℂ)*I*halfWave f k= -halfWave g k:=by
  let T:=fun t:ℝ=>trClock k t*(f t:ℂ)
  let U:=fun t:ℝ=>trClock k t*(g t:ℂ)
  let a:ℂ:=(k:ℂ)*I
  have F:Continuous f:=continuous_iff_continuousAt.mpr fun t=>(dg t).continuousAt
  have ut:IntegrableOn U (Ioi 0):=envelope_int cg j k
  have tt:IntegrableOn (fun t=>a*T t) (Ioi 0):=(envelope_int F h k).const_mul _
  have d(t:ℝ):HasDerivAt T (a*T t+U t) t:=by
    convert (pulse_derivative k t).mul (dg t).ofReal_comp using 1 <;> dsimp [a,T,U,Function.comp_def] <;> ring
  have v:Tendsto T atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (show Tendsto (fun t:ℝ=>A*Real.exp (-t)) atTop (𝓝 0) by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [T,norm_mul,trClock_unit,Real.norm_eq_abs] using h t ht
  have R:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_:t∈Ici 0)=>d t) (tt.add ut) v
  rw [integral_add tt ut,integral_const_mul] at R
  have z:T 0=0:=by simp [T,f0]
  rw [z,sub_zero] at R;change a*halfWave f k+halfWave g k=0 at R
  exact eq_neg_of_add_eq_zero_left R

theorem physical_outer_bounds(M:Model)(N k:ℝ):
    ‖halfWave (outerTest M N) k‖≤2/M.γ ∧
    |k| *‖halfWave (outerTest M N) k‖≤6/M.γ+8*|N|/M.γ^2:=by
  have h:expBound (outerTest M N) (2/M.γ):=fun _ ht=>(test_envelopes M N ht).1
  have j:expBound (outerTestD M N) (6/M.γ+8*|N|/M.γ^2):=fun _ ht=>(test_envelopes M N ht).2
  have c:Continuous (outerTestD M N):=by
    unfold outerTestD outerJacD outerJac
    have D:Continuous (outerDen M):=by unfold outerDen;fun_prop
    have P:Continuous (physicalB M true):=by unfold physicalB;simp only [ite_true];fun_prop
    fun_prop (disch:=first | exact fun t=>(den_pos M t).ne' | exact fun t=>pow_ne_zero _ (den_pos M t).ne')
  have r:=congrArg norm (ray_integration (outerTest_D M N) c h j (by simp [outerTest,outerJac]) k)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,norm_neg] at r
  exact ⟨halfWave_cap h k,r.trans_le (halfWave_cap j k)⟩

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.physical_outer_bounds
