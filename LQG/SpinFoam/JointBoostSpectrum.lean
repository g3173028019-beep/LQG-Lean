import LQG.SpinFoam.JointBoostEndpoint
import LQG.SpinFoam.MagneticEdgeAsymptotic

/-! Every fixed forward polarization has a uniform joint large-j and
far-boost profile along arbitrary diverging sequences Rᵢ and nᵢ. The
scaling is e^{(k+1)Rᵢ}, not a phenomenological fit to either separate limit. -/
namespace LQG.SpinFoam.Magnetic
open Complex Filter MeasureTheory Set Laplace
open scoped Topology
noncomputable section

def farRatio (γ:ℝ):ℂ:=2/(1+(γ:ℂ)*I)
theorem far_ratio_laplace (γ:ℝ):(-slope 0 γ)⁻¹=farRatio γ:=by
  rw [show -(slope 0 γ)=(1+(γ:ℂ)*I)/2 by simp [Laplace.slope];ring,inv_div,farRatio]

theorem joint_magnetic_profile (γ:ℝ)(k:ℕ)(R:ℕ→ℝ)(N:ℕ→ℕ)(hr:Tendsto R atTop atTop)(hn:Tendsto N atTop atTop):
  Tendsto (fun i:ℕ=>(Real.exp (R i):ℂ)^(k+1)*(Laplace.oscillation γ (R i) (N i))⁻¹*magneticTransfer γ (R i/2) (N i) k) atTop
    (𝓝 (farRatio γ^(k+1))):=by
  let a(i:ℕ):=radialParam (R i)
  have hA:Tendsto a atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (hr.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have mult:Tendsto (fun i:ℕ=>((N i).choose k:ℂ)/(N i:ℂ)^k) atTop (𝓝 (1/(k.factorial:ℂ))):=by
    simpa only [Function.comp_def,ofReal_div,ofReal_pow,ofReal_natCast,ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp ((normalized_binomial k).comp hn)
  have shift:Tendsto (fun i:ℕ=>(1:ℂ)+1/(N i:ℂ)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)).const_add (1:ℂ)).comp hn)
  have T:=(shift.mul mult).mul (joint_weight_laplace γ k N a hn hA (fun i=>Real.exp_pos _))
  have nz:(k.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have E:(1*(1/(k.factorial:ℂ)))*(↑k.factorial / (-slope 0 γ)^(k+1))=farRatio γ^(k+1):=by
    simp only [one_mul,one_div,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ nz,←inv_pow,far_ratio_laplace]
  rw [E] at T;apply T.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℕ))] with i hi
  have nc:(N i:ℂ)≠0:=Nat.cast_ne_zero.mpr hi.ne'
  have ec:(Real.exp (R i):ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have oc:Laplace.oscillation γ (R i) (N i)≠0:=exp_ne_zero _
  rw [transfer_moment,show 2*(R i/2)=R i by ring]
  dsimp only [a,weightedReduced];rw [inv_pow];field_simp;ring

theorem tip_carry (γ:ℝ)(R:ℕ→ℝ)(N:ℕ→ℕ)(hr:Tendsto R atTop atTop)(hn:Tendsto N atTop atTop):
  Tendsto (fun i:ℕ=>Real.exp (R i)*‖magneticTransfer γ (R i/2) (N i) 0‖) atTop (𝓝 ‖farRatio γ‖):=by
  simpa only [zero_add,pow_one,norm_mul,norm_inv,Laplace.oscillation,norm_exp_ofReal_mul_I,inv_one,mul_one,norm_real,
     Real.norm_of_nonneg (Real.exp_pos _).le] using (joint_magnetic_profile γ 0 R N hr hn).norm

theorem next_tip_dies (γ:ℝ)(R:ℕ→ℝ)(N:ℕ→ℕ)(hr:Tendsto R atTop atTop)(hn:Tendsto N atTop atTop):
  Tendsto (fun i:ℕ=>Real.exp (R i)*‖magneticTransfer γ (R i/2) (N i) 1‖) atTop (𝓝 0):=by
  have H:=(joint_magnetic_profile γ 1 R N hr hn).norm
  simp only [norm_mul,norm_pow,norm_inv,Laplace.oscillation,norm_exp_ofReal_mul_I,inv_one,mul_one,norm_real,
     Real.norm_of_nonneg (Real.exp_pos _).le] at H
  apply (H.div_atTop (Real.tendsto_exp_atTop.comp hr)).congr;intro i
  have nz:Real.exp (R i)≠0:=(Real.exp_pos _).ne';simp only [Function.comp_apply];field_simp <;> ring
#print axioms joint_magnetic_profile
#print axioms tip_carry
#print axioms next_tip_dies
end
end LQG.SpinFoam.Magnetic
