import LQG.Phenomenology.SolvableClockWDWQuantileError
import LQG.Phenomenology.SolvableClockWDWFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Finite-volume error in the actual stationary scattering amplitude
For every N≥1 and k, |G_N(k)-Γ(1-ik)| ≤ |k|/(24 N²).
Neither small k nor an unspecified pointwise asymptotic constant is needed. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SpectralDomain Set Real Filter MeasureTheory
open scoped Topology
noncomputable section

theorem gamma_integrand (k:ℝ):
    (∫v in Ioi (0:ℝ),(Real.exp (-v):ℂ)*branch (-Real.log v) k)=gphase k:=by
  rw [gphase,Complex.Gamma_eq_integral (by simp),Complex.GammaIntegral]
  apply setIntegral_congr_fun measurableSet_Ioi;intro v hv
  dsimp only;unfold branch
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),←Complex.ofReal_log hv.le]
  push_cast;congr 2;ring

theorem phase_integrable(k:ℝ){g:ℝ→ℝ}(hg:Measurable g):
    IntegrableOn (fun v:ℝ=>(Real.exp (-v):ℂ)*branch (g v) k) (Ioi 0):=by
  apply (integrableOn_exp_neg_Ioi 0).mono' (by apply Measurable.aestronglyMeasurable;unfold branch;fun_prop)
  apply Eventually.of_forall;intro t
  rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem exponential_moment (d:ℕ):
    IntegrableOn (fun v:ℝ=>v^d*exp (-v)) (Ioi 0) ∧
    (∫v in Ioi (0:ℝ),v^d*exp (-v))=(d.factorial:ℝ):=by
  constructor
  · simpa [IntegrableOn,Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(d:ℝ)) (b:=1) (by linarith [Nat.cast_nonneg (α:=ℝ) d]) one_pos one_pos
  · simpa [Real.rpow_natCast,Real.Gamma_nat_eq_factorial] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(d:ℝ)+1) (r:=1) (by positivity) one_pos

theorem branch_Lipschitz (k x y:ℝ):
    ‖branch x k-branch y k‖≤|k| *|x-y|:=by
  have E:branch (x-y) k*branch y k=branch x k:=by unfold branch;rw [←Complex.exp_add];push_cast;congr 1;ring
  rw [←E,show branch (x-y) k*branch y k-branch y k=(branch (x-y) k-1)*branch y k by ring,norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one]
  have R:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(x-y)*k)
  convert R using 1
  · unfold branch;push_cast;ring_nf
  · rw [Real.norm_eq_abs,abs_mul,mul_comm]

theorem finite_rate (n:ℕ)(k:ℝ):‖demodulate n k-gphase k‖≤|k|/(24*(count n)^2):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F:=fun v:ℝ=>(Real.exp (-v):ℂ)*branch (timeQ n v-centerTime n) k
  let G:=fun v:ℝ=>(Real.exp (-v):ℂ)*branch (-Real.log v) k
  have f:Integrable F μ:=phase_integrable k (by unfold timeQ inlet;fun_prop)
  have g:Integrable G μ:=phase_integrable k (by fun_prop)
  have E:demodulate n k=∫v,F v ∂μ:=full_front_change n _
  rw [E,←gamma_integrand];change ‖(∫v,F v ∂μ)-(∫v,G v ∂μ)‖≤_
  rw [←integral_sub f g]
  let H:=|k|/(48*(count n)^2)
  have p:=exponential_moment 2
  have r:‖∫v,(F-G) v ∂μ‖≤∫v,H*(v^2*Real.exp (-v)) ∂μ:=by
    apply norm_integral_le_of_norm_le (p.1.const_mul H)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    dsimp [F,G];rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have b:=quantile_finite_error n hv
    have q:=branch_Lipschitz k (timeQ n v-centerTime n) (-Real.log v)
    rw [sub_neg_eq_add,abs_of_nonneg b.1] at q
    calc _≤Real.exp (-v)*(|k| *(v^2/(48*(count n)^2))):=
           mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left b.2 (abs_nonneg k))) (Real.exp_pos _).le
         _=_:=by dsimp [H];ring
  rw [integral_const_mul,show (∫v,v^2*Real.exp (-v) ∂μ)=(2:ℝ) by simpa using p.2] at r
  exact r.trans_eq (by dsimp [H];ring)

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.finite_rate
