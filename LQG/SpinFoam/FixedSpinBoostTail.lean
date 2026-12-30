import LQG.SpinFoam.OutgoingBoostKernel
import LQG.SpinFoam.BoostRadialReturn

/-! For every strictly positive half-spin there is an explicit undamped
outgoing magnetic channel. Its modulus decays exactly like e^{-R},
too slowly to square-integrate with the Lorentzian Haar volume. -/
namespace LQG.SpinFoam.Magnetic
open Complex Filter MeasureTheory Set Finset Laplace
open scoped Topology
noncomputable section

def outgoingCoeff (γ:ℝ)(n:ℕ):ℂ:=((n:ℂ)+1)*(-1/(outgoingPower γ n+1))

theorem outgoing_nonzero(γ:ℝ){n:ℕ}(hn:0<n):outgoingCoeff γ n≠0:=by
  have h:outgoingPower γ n+1≠0:=by
    intro e;have z:=congrArg re e
    rw [add_re,one_re,zero_re,outgoing_re] at z
    have m:(0:ℝ)<n:=Nat.cast_pos.mpr hn;linarith
  apply mul_ne_zero (by exact_mod_cast (show (n:ℝ)+1≠0 by positivity))
  exact div_ne_zero (by norm_num) h

theorem fixed_spin_outgoing (γ:ℝ){n:ℕ}(hn:0<n):
  Tendsto (fun R:ℝ=>(Real.exp R:ℂ)*(oscillation γ R n)⁻¹*magneticTransfer γ (R/2) n 0) atTop
      (𝓝 (outgoingCoeff γ n)):=by
  apply ((reduced_rapidity_limit γ hn).const_mul ((n:ℂ)+1)).congr
  intro R
  rw [transfer_moment,show 2*(R/2)=R by ring]
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one,zero_add,pow_one,weightedReduced,pow_zero,one_mul]
  have A:(Real.exp R:ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos R).ne'
  have B:oscillation γ R n≠0:=exp_ne_zero _
  field_simp

theorem sinh_scaled_exp:Tendsto (fun R:ℝ=>Real.sinh R/Real.exp R) atTop (𝓝 (1/2:ℝ)):=by
  have T:=((tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2)).div_const 2
  simp only [zero_pow (by decide : 2≠0),sub_zero] at T
  apply T.congr;intro R
  rw [Real.sinh_eq,Real.exp_neg];field_simp

theorem edge_return_limit (γ:ℝ){n:ℕ}(hn:0<n):
  Tendsto (fun R:ℝ=>Real.sinh R^2*‖magneticTransfer γ (R/2) n 0‖^2) atTop
    (𝓝 ((‖outgoingCoeff γ n‖/2)^2)):=by
  have T:=(fixed_spin_outgoing γ hn).norm
  simp only [norm_mul,norm_inv,Laplace.oscillation,norm_exp_ofReal_mul_I,inv_one,mul_one,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at T
  have H:=(sinh_scaled_exp.mul T).pow 2
  convert H using 1
  · funext R;field_simp
  · ring
#print axioms fixed_spin_outgoing
#print axioms edge_return_limit
end
end LQG.SpinFoam.Magnetic
