import LQG.Phenomenology.SolvableClockGeneratorWindow
import LQG.Phenomenology.SolvableClockInverseMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Removing the singularity before separating the two outgoing impulse fronts
Translation of the two odd impulses generates two oppositely signed rational
kernels. Their order-two tails cancel: only a cubic inverse front moment remains.
All separate integrals in this reduction are absolutely convergent. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Poisson LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
noncomputable section

theorem impulse_cont (n:ℕ):Continuous (responseSite n):=continuous_iff_continuousAt.mpr fun t=>(sine_deriv (Site.statePoly n) t).continuousAt

theorem impulse_odd (n:ℕ)(t:ℝ):responseSite n (-t)= -responseSite n t:=by
  rw [impulse_all_volumes];simp only [profile,rapid_tanh,neg_div,Real.tanh_neg]
  rw [show 2*n+3=2*n+1+2 by omega];simp only [pow_add,pow_mul,pow_one,pow_two];ring

private theorem shift_image (U a:ℝ):(fun u:ℝ=>u+a) '' Ioi U=Ioi (U+a):=by
  ext t;constructor
  · rintro ⟨u,hu,rfl⟩;change U+a<u+a;linarith [show U<u from hu]
  · intro ht;exact ⟨t-a,(by change U<t-a;change U+a<t at ht;linarith),by ring⟩

theorem shift_tail (U a:ℝ)(f:ℝ→ℝ):
    (∫u in Ioi U,f (u+a))=∫t in Ioi (U+a),f t:=by
  have D (x:ℝ):HasDerivAt (fun x:ℝ=>x+a) 1 x:=(hasDerivAt_id x).add_const a
  have H:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Ioi U) measurableSet_Ioi
       (fun t _=>(D t).hasDerivWithinAt) (fun x _ y _ h=>by dsimp;linarith) f
  simpa only [shift_image,one_smul] using H.symm

theorem shift_int (U a:ℝ)(f:ℝ→ℝ):
    IntegrableOn (fun u=>f (u+a)) (Ioi U) ↔ IntegrableOn f (Ioi (U+a)):=by
  have D (x:ℝ):HasDerivAt (fun x:ℝ=>x+a) 1 x:=(hasDerivAt_id x).add_const a
  have H:=integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (s:=Ioi U) measurableSet_Ioi
       (fun t _=>(D t).hasDerivWithinAt) (fun x _ y _ h=>by dsimp;linarith) f
  simpa only [shift_image,one_smul] using H.symm

theorem square_int {U:ℝ}(hU:0<U):IntegrableOn (fun t:ℝ=>(t^2)⁻¹) (Ioi U):=by
  apply (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hU).congr_fun _ measurableSet_Ioi
  intro x hx;change x^(-(2:ℝ))=(x^2)⁻¹;rw [Real.rpow_neg (hU.trans hx).le,Real.rpow_two]

theorem square_mass {U:ℝ}(hU:0<U):(∫u in Ioi U,(u^2)⁻¹)=1/U:=by
  have H:=integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hU
  calc _=∫t in Ioi U,t^(-2:ℝ):=by apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;change (t^2)⁻¹=t^(-(2:ℝ));rw [Real.rpow_neg (hU.trans ht).le,Real.rpow_two]
       _=_:=by rw [H];norm_num;rw [Real.rpow_neg hU.le,Real.rpow_one]

theorem impulse_div_int (m:ℕ)(a:ℝ){U:ℝ}(hU:0<U):
    IntegrableOn (fun u=>responseSite m (u+a)/u^2) (Ioi U):=by
  have hm:=impulse_cont m
  apply ((square_int hU).const_mul (4*siteWeight m)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖responseSite m (u+a)/u^2‖≤(4*siteWeight m)*(u^2)⁻¹
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg u),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h:|rapid (u+a)|≤1:=by rw [rapid_tanh];exact (Real.abs_tanh_lt_one _).le
  simpa using impulse_bound (n:=0) h (le_refl _) (Nat.zero_le m)

theorem split_interval {f:ℝ→ℝ}{a b:ℝ}(hab:a≤b)(hi:IntegrableOn f (Ioi a)):
    (∫x in Ioi a,f x)=(∫x in Ioc a b,f x)+(∫x in Ioi b,f x):=by
  rw [←Ioc_union_Ioi_eq_Ioi hab,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hab))]

def sheet (m:ℕ)(a t:ℝ):ℝ:=responseSite m t/(t-a)^2

theorem translate_sheet (m:ℕ)(a:ℝ){U:ℝ}(hU:0<U):
    IntegrableOn (sheet m a) (Ioi (U+a)) ∧
    (∫u in Ioi U,responseSite m (u+a)/u^2)=∫t in Ioi (U+a),sheet m a t:=by
  have H:∀u,sheet m a (u+a)=responseSite m (u+a)/u^2:=fun u=>by simp [sheet]
  constructor
  · apply (shift_int U a _).mp;simpa only [H] using impulse_div_int m a hU
  · simpa only [H] using shift_tail U a (sheet m a)

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.translate_sheet
