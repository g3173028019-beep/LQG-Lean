import LQG.SpinFoam.FixedWeightLaplace
import LQG.SpinFoam.FixedMagneticMultiplicity
import LQG.SpinFoam.BoostMomentReduction
import LQG.SpinFoam.MagneticWeylReflection

/-! Every fixed magnetic distance k from either extremal-weight pole has
a calculable nonzero large-spin limit after removing the critical phase.
The k-dependence is a *complex geometric progression*, not a fit from
nearby modes. The reflected pole carries the conjugate progression. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Filter Set Laplace
open scoped Topology ComplexConjugate
noncomputable section

def poleRatio (γ R:ℝ):ℂ:=((↑(Real.cosh R):ℂ)+(γ:ℂ)*↑(Real.sinh R)*I)⁻¹
theorem pole_ratio_eq (γ R:ℝ):
  ((Real.exp R:ℂ)⁻¹)*(-(slope (radialParam R) γ))⁻¹=poleRatio γ R:=by
  have H:=transmission_eq γ R
  rw [transmission,Real.exp_neg,ofReal_inv] at H
  have pi0:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ pi0
  unfold poleRatio
  simpa only [inv_neg,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H

theorem pole_profile (γ r:ℝ)(k:ℕ):
    Tendsto (fun n:ℕ=>(oscillation γ (2*r) n)⁻¹*magneticTransfer γ r n k) atTop
      (𝓝 ((poleRatio γ (2*r))^(k+1))):=by
  let a:=radialParam (2*r);let b:=((Real.exp (2*r):ℂ)⁻¹)^(k+1)
  have mult:Tendsto (fun n:ℕ=>(n.choose k:ℂ)/(n:ℂ)^k) atTop (𝓝 (1/(k.factorial:ℂ))):=by
    simpa only [Function.comp_def,ofReal_div,ofReal_pow,ofReal_natCast,ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (normalized_binomial k)
  have shift:Tendsto (fun n:ℕ=>(1:ℂ)+1/(n:ℂ)) atTop (𝓝 1):=by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)).const_add (1:ℂ))
  have H:=(((shift.mul mult).mul (fixed_weight_laplace (a:=a) (Real.exp_pos _) γ k)).mul_const b)
  have e:(1*(1/(k.factorial:ℂ))*(↑k.factorial/(-slope a γ)^(k+1)))*b=(poleRatio γ (2*r))^(k+1):=by
    have nz:(k.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have base:(1/(k.factorial:ℂ))*(↑k.factorial/(-slope a γ)^(k+1))=((-slope a γ)⁻¹)^(k+1):=by
      simp only [one_div,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ nz,one_mul,inv_pow]
    simp only [one_mul];rw [base,←pole_ratio_eq,mul_pow];exact mul_comm _ _
  rw [e] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnC:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  rw [transfer_moment]
  have o:(oscillation γ (2*r) n)≠0:=Complex.exp_ne_zero _
  change (1+1/(n:ℂ))*((n.choose k:ℂ)/(n:ℂ)^k)*((n:ℂ)^(k+1)*(∫t in Ioi (0:ℝ),weightedReduced a γ n k t))*b=
    (oscillation γ (2*r) n)⁻¹*(oscillation γ (2*r) n*_*b*_)
  field_simp;ring

theorem reflected_pole_profile (γ r:ℝ)(k:ℕ):
   Tendsto (fun n:ℕ=>conj ((oscillation γ (2*r) n)⁻¹)*magneticTransfer γ r n (n-k)) atTop
      (𝓝 ((conj (poleRatio γ (2*r)))^(k+1))):=by
  have T:=Complex.continuous_conj.continuousAt.tendsto.comp (pole_profile γ r k)
  rw [map_pow] at T
  exact T.congr' (by filter_upwards [eventually_ge_atTop k] with n hn;simp [conjugate_magnetic_weights γ r hn])

#print axioms pole_profile
#print axioms reflected_pole_profile
end
end LQG.SpinFoam.Magnetic
