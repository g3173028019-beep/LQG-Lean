import LQG.Phenomenology.CubicalGaussVariance

/-! # The natural large-spin scale of a vertex Gauss rotation
For fixed base twice-spins n_e and any fixed frames, multiply all n_e
by m. A group rotation about k by t/√m then has a normalized return
amplitude converging to exp(−t² variance_k/2). If the variance is zero
this includes the degenerate characteristic function 1. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.SpinFoam
open LQG.SpinFoam.Edge (ray)
open Filter Real Finset
open scoped Topology BigOperators
noncomputable section
variable {E:Type*} [Fintype E]

def scaledAngle (t:ℝ) (m:ℕ):ℝ:=t / √(m:ℝ)

theorem scaledAngle_zero (t:ℝ):Tendsto (scaledAngle t) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem sine_window (t:ℝ):Tendsto (fun m:ℕ=>(m:ℝ)*sin (scaledAngle t m/2)^2)
    atTop (𝓝 (t^2/4)):=by
  have ha:=((scaledAngle_zero t).div_const 2)
  rw [zero_div] at ha
  have hs:=(continuous_sinc.tendsto 0).comp ha
  rw [sinc_zero] at hs
  have hh:=(hs.pow 2).const_mul (t^2/4);rw [one_pow,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (t^2/4)*sinc (scaledAngle t m/2)^2=_
  by_cases ht:t=0
  · simp [ht,scaledAngle]
  have hsm:0<sqrt (m:ℝ):=by positivity
  have hsm2: (sqrt (m:ℝ))^2=(m:ℝ):=sq_sqrt (by positivity)
  unfold scaledAngle;rw [sinc_of_ne_zero (div_ne_zero (div_ne_zero ht hsm.ne') (by norm_num : (2:ℝ)≠0))]
  field_simp;ring_nf;rw [hsm2];ring

def normalizedReturn (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):ℂ:=
   inner ℂ (embed (magneticProduct n F))
       ((bouquet E).gaugeL2 (fun _=>about k t) (embed (magneticProduct n F))) / (haarMass n:ℂ)

theorem repeated_return (n:E→ℕ) (F:E→SU2) (k:Fin 3) (m:ℕ) (t:ℝ):
   normalizedReturn (fun e=>m*n e) F k t =
     ((attenuation n (transverse F k) (sin (t/2)^2))^m:ℝ):=by
  have hm:(haarMass (fun e=>m*n e):ℂ)≠0:=by exact_mod_cast (haarMass_pos _).ne'
  simp only [normalizedReturn,magnetic_characteristic,mul_div_cancel_left₀ _ hm]
  simp only [attenuation,←Finset.prod_pow,magReturn,transverse,←pow_mul,Nat.mul_comm m]

theorem central_return (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
    Tendsto (fun m:ℕ=>normalizedReturn (fun e=>m*n e) F k (scaledAngle t m)) atTop
       (𝓝 ((exp (-(t^2)*meanSquare n F k/2):ℝ):ℂ)):=by
  let P:=attenuation n (transverse F k)
  have hP:P 0=1:=by simp [P,attenuation]
  let y:ℕ→ℝ:=fun m=>sin (scaledAngle t m/2)^2
  have hy:Tendsto y atTop (𝓝 0):=by
    simpa [y] using ((continuous_sin.tendsto _).comp ((scaledAngle_zero t).div_const 2)).pow 2
  let A:=∑e,(n e:ℝ)*transverse F k e
  let L:ℝ→ℝ:=fun x=>log (P x)
  have hL0:L 0=0:=by simp [L,hP]
  have hPT:HasDerivAt P (-A) 0:=attenuation_tangent .. 
  have hL:HasDerivAt L (-A) 0:=by
    simpa only [hP,div_one] using (hPT.log (hP.trans_ne one_ne_zero))
  have hd:=((continuousAt_dslope_same.mpr hL.differentiableAt).tendsto).comp hy
  rw [dslope_same,hL.deriv] at hd
  have hyL:Tendsto (fun m:ℕ=>(m:ℝ)*L (y m)) atTop (𝓝 (t^2/4*(-A))):=by
    apply ((sine_window t).mul hd).congr;intro m
    have h:=sub_smul_dslope L 0 (y m)
    rw [sub_zero,smul_eq_mul,hL0,sub_zero] at h
    change ((m:ℝ)*y m)*dslope L 0 (y m)=(m:ℝ)*L (y m)
    rw [mul_assoc,h]
  have hbase:∀ᶠ m in atTop,0<P (y m):=by
    have hp:=((attenuation_tangent n (transverse F k)).continuousAt.tendsto).comp hy
    change Tendsto _ _ (𝓝 (P 0)) at hp;rw [hP] at hp;exact hp.eventually (lt_mem_nhds zero_lt_one)
  have hh:=Complex.continuous_ofReal.tendsto _ |>.comp ((continuous_exp.tendsto _).comp hyL)
  rw [show t^2/4*(-A)= -(t^2)*meanSquare n F k/2 by dsimp [meanSquare,A];ring] at hh
  apply hh.congr';filter_upwards [hbase] with m hm
  rw [repeated_return];change ((exp ((m:ℝ)*log (P (y m))):ℝ):ℂ)=((P (y m)^m:ℝ):ℂ)
  rw [exp_natCast_mul,exp_log hm]

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.central_return
