import LQG.Phenomenology.SolvableClockWDWSharpDetector
import LQG.Phenomenology.SolvableClockWDWFlux
import LQG.Phenomenology.SolvableClockLaplace

/-! # Preparing a concrete state with a prescribed outgoing volume profile
The factor conjugate Γ is relative to the exact Jacobi/Wheeler–DeWitt phase,
not a change of physical measure. Its inverse grows on the positive axis.
For a>π/2 the pointwise matching estimate therefore applies without cutoff. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet Real Complex Set MeasureTheory Filter
open scoped ComplexConjugate ENNReal
noncomputable section

def prepScale (a:ℝ):ℝ:=Real.sqrt (Real.pi*a^3/2)
def prepared (a k:ℝ):ℂ:= -I*(prepScale a:ℂ)*(Real.exp (-a*k):ℂ)/conj (gphase k)

theorem nonzero_gamma {k:ℝ}(hk:0<k):gphase k≠0:=by
  intro z
  have H:=gamma_flux hk
  rw [z,norm_zero,zero_pow (by decide : 2≠0)] at H
  exact (ne_of_gt (div_pos (mul_pos pi_pos hk) (Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)))) H.symm

theorem prepScale_nonneg (a:ℝ):0≤prepScale a:=Real.sqrt_nonneg _

theorem prep_meas(a:ℝ):Measurable (prepared a):=by
  have G:=gphase_cont.measurable
  unfold prepared;fun_prop

theorem gamma_inverse_bound {k:ℝ}(hk:0<k):
    (‖gphase k‖)⁻¹≤Real.exp (Real.pi*k/2):=by
  let x:=Real.pi*k
  have pos:0<x:=mul_pos pi_pos hk
  have sh:0<Real.sinh x:=Real.sinh_pos_iff.mpr pos
  have c:Real.cosh x≤Real.exp x:=by
    rw [Real.cosh_eq];linarith only [Real.exp_le_exp.mpr (show -x≤x by linarith)]
  have S:Real.sinh x≤x*Real.exp x:=by
    have h:=(le_div_iff₀ sh).mp (coth_quadratic pos).1
    exact (by simpa using h : Real.sinh x≤x*Real.cosh x).trans (mul_le_mul_of_nonneg_left c pos.le)
  have q:(‖gphase k‖⁻¹)^2≤(Real.exp (x/2))^2:=by
    rw [inv_pow,gamma_flux hk,inv_div,← Real.exp_natCast_mul]
    change Real.sinh x/x≤Real.exp (2*(x/2))
    rw [div_le_iff₀ pos,show 2*(x/2)=x by ring,mul_comm];exact S
  nlinarith only [q,inv_nonneg.mpr (norm_nonneg (gphase k)),(Real.exp_pos (x/2)),sq_nonneg (‖gphase k‖⁻¹-Real.exp (x/2))]

theorem prep_norm (a k:ℝ):‖prepared a k‖=prepScale a*Real.exp (-a*k)/‖gphase k‖:=by
  simp only [prepared,norm_div,norm_mul,norm_neg,norm_I,norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (prepScale_nonneg a),Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]

theorem prep_weight {a k:ℝ}(ha:0<a)(hk:0<k):
    firstWeight k*‖prepared a k‖^2=4*a^3*k^2*Real.exp (-(2*a)*k):=by
  rw [prep_norm,div_pow,mul_pow,gamma_flux hk]
  have eq:(Real.exp (-a*k))^2=Real.exp (-(2*a)*k):=by rw [←Real.exp_natCast_mul];congr 1;push_cast;ring
  have z:(prepScale a)^2=Real.pi*a^3/2:=Real.sq_sqrt (by positivity)
  rw [eq,z,firstWeight];field_simp [hk.ne',pi_ne_zero,(Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)).ne'];ring

theorem prep_phys {a:ℝ}(ha:0<a):MemLp (prepared a) 2 physicalMeasure:=by
  apply (memLp_two_iff_integrable_sq_norm (prep_meas a).aestronglyMeasurable).mpr
  rw [physicalMeasure,integrable_withDensity_iff (by unfold firstWeight;fun_prop)
    (show ∀ᵐ x ∂positiveAxis, ENNReal.ofReal (firstWeight x)<⊤ from Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  have H:Integrable (laplace 2 ((2*a:ℝ):ℂ)) positiveAxis:=laplace_integrable 2 (by simpa using (mul_pos (by norm_num:0<(2:ℝ)) ha))
  apply (H.norm.const_mul (4*a^3)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [ENNReal.toReal_ofReal (Quadrature.weight_pos hk).le,mul_comm (‖prepared a k‖^2) (firstWeight k),prep_weight ha hk]
  rw [laplace_norm _ _ hk.le,Complex.ofReal_re];ring

theorem prepared_input {a:ℝ}(ha:Real.pi/2<a):ResolvedInput (prepared a):=by
  have hpos:0<a-Real.pi/2:=by linarith
  have int(d:ℕ):Integrable (fun k:ℝ=>k^d*‖prepared a k‖) positiveAxis:=by
    apply ((laplace_integrable d (a:=((a-Real.pi/2:ℝ):ℂ)) (by simpa)).norm.const_mul (prepScale a)).mono' (by have e:Measurable (prepared a):=prep_meas a;apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have l0:0≤k^d*‖prepared a k‖:=mul_nonneg (pow_nonneg hk.le _) (norm_nonneg _)
    rw [Real.norm_of_nonneg l0,prep_norm,laplace_norm _ _ hk.le,Complex.ofReal_re,div_eq_mul_inv]
    have h:=mul_le_mul_of_nonneg_left (gamma_inverse_bound hk) (show 0≤k^d*(prepScale a*Real.exp (-a*k)) from mul_nonneg (pow_nonneg hk.le _) (mul_nonneg (prepScale_nonneg a) (Real.exp_pos _).le))
    calc _≤k^d*(prepScale a*Real.exp (-a*k))*Real.exp (Real.pi*k/2):=by linarith only [h]
         _=prepScale a*(k^d*Real.exp (-(a-Real.pi/2)*k)):=by
           rw [show -(a-Real.pi/2)*k=(-a*k)+(Real.pi*k/2) by ring,Real.exp_add];ring
  exact ⟨prep_phys (by linarith only [ha,pi_pos]),(prep_meas a).aestronglyMeasurable,by simpa using int 1,int 2⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.prepared_input
