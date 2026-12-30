import LQG.SpinFoam.FixedSpinBoostTail

/-! At fixed n=2j, all nonextreme polarizations are subleading in the
far hyperbolic radial region, including the delicate exactly central weight.
A geometric-mean bound works at once without discarding a logarithmic tail. -/
namespace LQG.SpinFoam.Magnetic
open Complex Filter MeasureTheory Set Laplace
open scoped Topology ComplexConjugate
noncomputable section

def dampMoment (γ R:ℝ)(n k:ℕ)(t:ℝ):ℂ:=((Real.exp (-R)*t:ℝ):ℂ)^k*reduced (radialParam R) γ n t
theorem radial_exp_sq (R:ℝ):Real.exp (-R)^2=radialParam R:=by rw [sq,←Real.exp_add,radialParam];congr 1;ring

theorem decay_major (γ R:ℝ){n k:ℕ}(hk:k<n){t:ℝ}(ht:0<t):
   ‖dampMoment γ R n k t‖ ≤ (1+t)^((outgoingPower γ n).re+(k:ℝ)/2):=by
  let a:=radialParam R;let X:=1+t;let Y:=1+a*t;let z:=Real.exp (-R)*t
  let p:=(outgoingPower γ n).re;let v:ℝ:=k/2
  have a0:0 ≤ a:=(Real.exp_pos _).le
  have X0:0<X:=by dsimp [X];positivity
  have Y1:1 ≤ Y:=le_add_of_nonneg_right (mul_nonneg a0 ht.le)
  have Y0:0<Y:=zero_lt_one.trans_le Y1
  have z0:0 ≤ z:=mul_nonneg (Real.exp_pos _).le ht.le
  have v0:0 ≤ v:=by dsimp [v];positivity
  have pv:p+v ≤ 0:=by
    have H:(k:ℝ)<n:=by exact_mod_cast hk
    dsimp [p,v];rw [outgoing_re];linarith
  have z2:z^2 ≤ X*Y:=by dsimp [X,Y,z];rw [mul_pow,radial_exp_sq];dsimp [a];nlinarith [mul_nonneg a0 ht.le]
  have zp:z^k ≤ X^v*Y^v:=by
    calc z^k=(z^2:ℝ)^v:=by rw [←Real.rpow_two,←Real.rpow_mul z0];dsimp [v];rw [show 2*((k:ℝ)/2)=k by ring,Real.rpow_natCast]
         _ ≤ (X*Y)^v:=Real.rpow_le_rpow (sq_nonneg z) z2 v0
         _ = _ :=Real.mul_rpow X0.le Y0.le
  rw [dampMoment,split_powers γ n a0 ht.le,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg z0,norm_mul,
    norm_cpow_eq_rpow_re_of_pos X0,norm_cpow_eq_rpow_re_of_pos Y0,conj_re]
  change z^k*(X^p*Y^p) ≤ X^(p+v)
  calc
    _ ≤ (X^v*Y^v)*(X^p*Y^p):=mul_le_mul_of_nonneg_right zp (mul_nonneg (Real.rpow_nonneg X0.le _) (Real.rpow_nonneg Y0.le _))
    _ = X^(p+v)*Y^(p+v):=by rw [Real.rpow_add X0,Real.rpow_add Y0];ring
    _ ≤ _:=mul_le_of_le_one_right (Real.rpow_nonneg X0.le _) (Real.rpow_le_one_of_one_le_of_nonpos Y1 pv)

theorem interior_damped_integral (γ:ℝ){n k:ℕ}(hk:0<k)(hn:k<n):
   Tendsto (fun R:ℝ=>∫t in Ioi (0:ℝ),dampMoment γ R n k t) atTop (𝓝 0):=by
  let p:=(outgoingPower γ n).re+(k:ℝ)/2
  have hp:p < -1:=by
    dsimp [p];rw [outgoing_re];have h:(k:ℝ)<n:=by exact_mod_cast hn
    linarith
  have m(R:ℝ):Measurable (dampMoment γ R n k):=by unfold dampMoment reduced phase amp;fun_prop
  have b(R:ℝ):∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖dampMoment γ R n k t‖ ≤ (1+t)^p:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact decay_major γ R hn ht
  have hR:Tendsto radialParam atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have lim:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),Tendsto (fun R:ℝ=>dampMoment γ R n k t) atTop (𝓝 (0:ℂ)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have x:1+t≠0:=ne_of_gt (by linarith [mem_Ioi.mp ht])
    have c:ContinuousAt (fun a:ℝ=>reduced a γ n t) 0:=by unfold reduced phase amp;fun_prop (disch:=simp [x])
    have e:=(((Complex.continuous_ofReal.continuousAt.tendsto).comp (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const t)).pow k).mul (c.tendsto.comp hR)
    simpa only [dampMoment,zero_mul,ofReal_zero,zero_pow hk.ne',Function.comp_def] using e
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (fun t:ℝ=>(1+t)^p)
    (Eventually.of_forall fun R=>(m R).aestronglyMeasurable) (Eventually.of_forall b) (shift_integrable hp) lim

theorem scaled_interior (γ:ℝ){n k:ℕ}(hk:0<k)(hn:k<n):
    Tendsto (fun R:ℝ=>Real.exp R*‖magneticTransfer γ (R/2) n k‖) atTop (𝓝 0):=by
  have T:=((interior_damped_integral γ hk hn).const_mul (((n:ℂ)+1)*(n.choose k:ℂ))).norm
  simp only [mul_zero,norm_zero] at T
  apply T.congr;intro R
  have A:(Real.exp R:ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos R).ne'
  have e:(Real.exp R:ℂ)*magneticTransfer γ (R/2) n k=
      Laplace.oscillation γ R n*((((n:ℂ)+1)*(n.choose k:ℂ))*∫t in Ioi (0:ℝ),dampMoment γ R n k t):=by
    rw [transfer_moment,show 2*(R/2)=R by ring]
    simp only [dampMoment,Complex.ofReal_mul,mul_pow,Real.exp_neg,ofReal_inv,weightedReduced,mul_assoc,integral_const_mul,pow_succ]
    field_simp
  rw [←Real.norm_of_nonneg (Real.exp_pos R).le,←Complex.norm_real,←norm_mul,e]
  simp only [norm_mul,Laplace.oscillation,norm_exp_ofReal_mul_I,one_mul]
#print axioms interior_damped_integral
#print axioms scaled_interior
end
end LQG.SpinFoam.Magnetic
