import LQG.Phenomenology.ThiemannQuantumCotChart
import LQG.Phenomenology.ThiemannVolumeWeakTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The physical b-Fourier chart touches the extension wall quadratically
This relates the kinematic Fourier domain statement to a specific finite
physical holonomy, b*=π/2+arctan γ. It is not the WDW b=0 endpoint. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.QuantumDensity LQG.Phenomenology.TRFourier Real Filter Set
open scoped Topology
noncomputable section

def wallB (M:Model):ℝ:=π/2+arctan M.γ
def physicalB (M:Model)(outside:Bool)(t:ℝ):ℝ:=π/2+arctan (M.γ*(if outside then cosh t else cos t))

theorem cot_physicalB (M:Model)(out:Bool)(t:ℝ):
    cot (physicalB M out t)=if out then outerY M (wall+t) else innerY M (wall-t):=by
  have h(a:ℝ):cot (π/2+arctan a)= -a:=by
    rw [cot_eq_cos_div_sin,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub,one_mul,zero_mul,add_zero,neg_div,←tan_eq_sin_div_cos,tan_arctan]
  cases out <;> simp [physicalB,h,outerY,innerY,wall,Real.sin_sub]

theorem arctan_contract (x y:ℝ):|arctan x-arctan y|≤|x-y|:=by
  have h:LipschitzWith 1 arctan:=lipschitzWith_of_nnNorm_deriv_le differentiable_arctan (by
    intro s;change ‖deriv arctan s‖≤(1:ℝ)
    rw [Real.deriv_arctan,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith [sq_nonneg s])
  simpa [edist_dist] using! h x y

theorem cos_quad (t:ℝ):|cos t-1|≤t^2/2:=by
  have h:cos t-1= -2*sin (t/2)^2:=by
    calc cos t-1=cos (t/2)^2-sin (t/2)^2-1:=by rw [←cos_two_mul',show 2*(t/2)=t by ring]
         _=_:=by linarith [sin_sq_add_cos_sq (t/2)]
  rw [h,abs_mul,abs_of_nonneg (sq_nonneg (sin (t/2)))];norm_num
  have z:=pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=t/2)) 2;rw [sq_abs,sq_abs] at z
  nlinarith only [z]

theorem cosh_quad : ∀ᶠ t:ℝ in 𝓝[>] 0, |cosh t-1|≤2*t^2:=by
  have hd:HasDerivAt (fun t:ℝ=>sinh (t/2)) (1/2) 0:=by simpa using (((hasDerivAt_id (0:ℝ)).div_const 2).sinh)
  have L:Tendsto (fun t:ℝ=>sinh (t/2)/t) (𝓝[>] 0) (𝓝 (1/2)):=by
    simpa [div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero_right
  filter_upwards [L.eventually (gt_mem_nhds (show (1/2:ℝ)<1 by norm_num)),self_mem_nhdsWithin] with t h ht
  have ht':0<t:=ht
  have p:0≤sinh (t/2):=sinh_nonneg_iff.mpr (by positivity)
  have b:= (div_lt_iff₀ ht').mp h
  rw [show cosh t-1=2*sinh (t/2)^2 by
    calc cosh t-1=cosh (t/2)^2+sinh (t/2)^2-1:=by rw [←cosh_two_mul,show 2*(t/2)=t by ring]
         _=_:=by linarith [cosh_sq_sub_sinh_sq (t/2)],abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show sinh (t/2)≤t by linarith)) (show 0≤t+sinh (t/2) by linarith)]

theorem quadratic_touch (M:Model)(out:Bool):∀ᶠ t:ℝ in 𝓝[>] 0,
    0<t ∧ |physicalB M out t-wallB M|≤1 ∧ |physicalB M out t-wallB M|≤(2*M.γ)*t^2:=by
  have limit:Tendsto (fun t:ℝ=>physicalB M out t-wallB M) (𝓝 0) (𝓝 0):=by
    have h:Continuous (fun t:ℝ=>physicalB M out t-wallB M):=by cases out <;> simp [physicalB] <;> fun_prop
    have H:=h.continuousAt (x:=0) |>.tendsto
    cases out <;> simpa [physicalB,wallB] using H
  filter_upwards [self_mem_nhdsWithin,cosh_quad,(limit.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<1 by norm_num))).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with t ht hv h1
  refine ⟨ht,h1.le,?_⟩
  unfold physicalB wallB;rw [add_sub_add_left_eq_sub];apply (arctan_contract ..).trans
  rw [show M.γ*(if out then cosh t else cos t)-M.γ=M.γ*((if out then cosh t else cos t)-1) by ring,abs_mul,abs_of_pos M.γ_pos]
  apply (mul_le_mul_of_nonneg_left (show |(if out then cosh t else cos t)-1|≤2*t^2 by cases out;exact (cos_quad t).trans (by nlinarith [sq_nonneg t]);exact hv) M.γ_pos.le).trans_eq;ring

theorem finite_wall_slope (M:Model)(out:Bool)(g:Hilb):
    Tendsto (fun t:ℝ=>(wave g (physicalB M out t)-wave g (wallB M))/(t:ℂ)) (𝓝[>] 0) (𝓝 0):=
  finite_volume_tangent (t:=id) (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) (quadratic_touch M out) g

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.finite_wall_slope
