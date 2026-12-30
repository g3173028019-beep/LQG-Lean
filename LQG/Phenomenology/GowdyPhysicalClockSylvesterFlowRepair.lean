import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Exact bounded-band Sylvester flow used for the genuine nonlinear
Gowdy physical clock. Treat the two band Hilbert spaces separately:
no identification of their spectra or a globally bounded physical
Hamiltonian is assumed. -/
namespace LQG.Phenomenology.GowdyPhysicalClockSylvesterFlowRepair
open NormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 400000

noncomputable def sylvester (H : E →L[ℂ] E) (H0 : F →L[ℂ] F) :
    (F →L[ℂ] E) →L[ℂ] (F →L[ℂ] E) :=
  ContinuousLinearMap.compL ℂ F E E H+(ContinuousLinearMap.compL ℂ F F E).flip H0
lemma sylvester_apply (H : E →L[ℂ] E) (H0 : F →L[ℂ] F) (B : F →L[ℂ] E) :
    sylvester H H0 B=H.comp B+B.comp H0 := rfl

noncomputable def flowZ (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (B : F →L[ℂ] E) (z : ℂ) : F →L[ℂ] E :=
  (exp (z • (-H))).comp (B.comp (exp (z • (-H0))))

noncomputable def flow (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (B : F →L[ℂ] E) (r : ℝ) : F →L[ℂ] E := flowZ H H0 B r

theorem actual_flow_derivative_complex (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (B : F →L[ℂ] E) (z : ℂ) :
    HasDerivAt (flowZ H H0 B) (-(sylvester H H0 (flowZ H H0 B z))) z := by
  have hl := hasDerivAt_exp_smul_const' (-H) z
  have hr := hasDerivAt_exp_smul_const (-H0) z
  have hb : HasDerivAt (fun _ : ℂ => B) 0 z := hasDerivAt_const _ _
  have hd := hl.clm_comp (hb.clm_comp hr)
  convert hd using 1
  all_goals first | rfl | (
    rw [sylvester_apply]
    ext x
    change -(H ((exp (z • (-H))) (B ((exp (z • (-H0))) x)))+
      (exp (z • (-H))) (B ((exp (z • (-H0))) (H0 x)))) =
      (-H) ((exp (z • (-H))) (B ((exp (z • (-H0))) x)))+
      (exp (z • (-H))) ((0 : F →L[ℂ] E) ((exp (z • (-H0))) x)+
        B ((exp (z • (-H0))) ((-H0) x)))
    simp <;> abel)

set_option backward.isDefEq.respectTransparency false in
/-- The real-parameter bounded-band semigroup derivative, including both
interacting and free distinct positive-frequency operators. -/
theorem actual_flow_derivative (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (B : F →L[ℂ] E) (r : ℝ) :
    HasDerivAt (flow H H0 B) (-(sylvester H H0 (flow H H0 B r))) r :=
  by
    change HasDerivAt (fun x : ℝ => flowZ H H0 B (x:ℂ))
      (-(sylvester H H0 (flowZ H H0 B (r:ℂ)))) r
    exact (by
      simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using
        (actual_flow_derivative_complex H H0 B (r:ℂ)).scomp r Complex.ofRealCLM.hasDerivAt)

lemma actual_flow_zero (H : E →L[ℂ] E) (H0 : F →L[ℂ] F) (B : F →L[ℂ] E) :
    flow H H0 B 0=B := by
  unfold flow flowZ
  simp
  ext x
  rfl

/-- The homogeneous Sylvester flow obeys the correct left/right
equation as well, allowing uniqueness with the actual decay bound. -/
theorem actual_flow_commutes_sylvester (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (B : F →L[ℂ] E) (z : ℂ) :
    flowZ H H0 (sylvester H H0 B) z=sylvester H H0 (flowZ H H0 B z) := by
  have hl0 : Commute H (z • (-H)) := ((Commute.refl H).neg_right).smul_right z
  have hr0 : Commute H0 (z • (-H0)) := ((Commute.refl H0).neg_right).smul_right z
  have hl : Commute H (exp (z • (-H))) := hl0.exp_right
  have hr : Commute H0 (exp (z • (-H0))) := hr0.exp_right
  have hL : H.comp (exp (z • (-H)))=(exp (z • (-H))).comp H := hl.eq
  have hR : H0.comp (exp (z • (-H0)))=(exp (z • (-H0))).comp H0 := hr.eq
  ext x
  simp only [flowZ,sylvester_apply,FunLike.coe_add,Pi.add_apply,ContinuousLinearMap.comp_apply,map_add]
  have hhL := congrArg (fun T : E →L[ℂ] E => T (B ((exp (z • (-H0))) x))) hL
  have hhR := congrArg (fun T : F →L[ℂ] F => T x) hR
  simp only [ContinuousLinearMap.comp_apply] at hhL hhR
  rw [hhL,hhR]

/-- The actual original quadratic clock relation implies the Sylvester
right hand side; no unproved intertwining of the two clocks assumed. -/
theorem actual_sylvester_algebra (H : E →L[ℂ] E) (H0 : F →L[ℂ] F)
    (J : F →L[ℂ] E) :
    sylvester H H0 (H.comp J-J.comp H0) =
      (H*H).comp J-J.comp (H0*H0) := by
  ext x
  simp only [sylvester_apply,FunLike.coe_add,FunLike.coe_sub,Pi.add_apply,Pi.sub_apply,
    ContinuousLinearMap.comp_apply,map_sub]
  change H (H (J x))+H (J (H0 x))-
    (H (J (H0 x))+J (H0 (H0 x)))=H (H (J x))-J (H0 (H0 x))
  abel

#print axioms actual_flow_derivative_complex
#print axioms actual_flow_derivative
#print axioms actual_flow_commutes_sylvester
#print axioms actual_sylvester_algebra
end LQG.Phenomenology.GowdyPhysicalClockSylvesterFlowRepair
