import LQG.SpinFoam.MelonTraceResonanceCurve
import LQG.SpinFoam.MelonCharacterCoordinateUniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Analytic scalar bridge for the generic relative-character chart.
Every nonzero Gram pivot and regular discriminant has a locally
smooth complex square root anchored at its chosen base root.
For a regular closed eigenvalue r0, log eigenvalue coordinates
w↦r0 exp(w)+(r0 exp(w))⁻¹ are genuine local complex trace coordinates
because the derivative r0−r0⁻¹ is nonzero. This leaf is pending
Mathlib; the corresponding field and differential algebra are
already core checked. -/
namespace LQG.SpinFoam.Melon
open Complex Filter
open scoped Topology
noncomputable section

def nearRoot (s : ℂ) (z : ℂ) : ℂ :=
  s*exp (log (z/s^2)/2)

lemma near_root_value (s : ℂ) (hs:s≠0) : nearRoot s (s^2)=s := by
  unfold nearRoot
  rw [div_self (pow_ne_zero _ hs),log_one,zero_div,exp_zero,mul_one]

theorem near_root_square (s z : ℂ) (hs:s≠0) (hz:z≠0) :
    nearRoot s z^2=z := by
  unfold nearRoot
  rw [mul_pow,pow_two,←exp_add]
  have E : log (z/s^2)/2+log (z/s^2)/2=log (z/s^2) := by ring
  rw [E,exp_log (div_ne_zero hz (pow_ne_zero _ hs))]
  field_simp [hs]

theorem near_root_contDiffAt (s : ℂ) (hs:s≠0) :
    ContDiffAt ℂ ⊤ (nearRoot s) (s^2) := by
  have A : ContDiffAt ℂ ⊤ (fun z:ℂ=>z/s^2) (s^2) := by fun_prop
  have B : (fun z:ℂ=>z/s^2) (s^2)=1 := div_self (pow_ne_zero _ hs)
  have L : ContDiffAt ℂ ⊤ log ((fun z:ℂ=>z/s^2) (s^2)) := by
    rw [B]
    exact Complex.contDiffAt_log Complex.one_mem_slitPlane
  have Q := L.comp (s^2) A
  unfold nearRoot
  have H : ContDiffAt ℂ ⊤ (fun z:ℂ=>log (z/s^2)/2) (s^2) := Q.div_const _
  exact contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp _ H)

def chosenTraceRoot (δ0 : ℂ) (T : ℂ) : ℂ :=
  (T+nearRoot δ0 (T^2-4))/2

theorem chosen_trace_root_characteristic (δ0 T : ℂ) (hδ:δ0≠0)
    (hT:T^2-4≠0) :
    (chosenTraceRoot δ0 T)^2-T*chosenTraceRoot δ0 T+1=0 := by
  have H:=near_root_square δ0 (T^2-4) hδ hT
  unfold chosenTraceRoot
  linear_combination H/4

theorem chosen_trace_root_smooth (δ0 T0 : ℂ) (hδ:δ0≠0)
    (h0:δ0^2=T0^2-4) : ContDiffAt ℂ ⊤ (chosenTraceRoot δ0) T0 := by
  have R:ContDiffAt ℂ ⊤ (nearRoot δ0) (T0^2-4) := h0 ▸ near_root_contDiffAt δ0 hδ
  have T:ContDiffAt ℂ ⊤ (fun T:ℂ=>T^2-4) T0 := by fun_prop
  unfold chosenTraceRoot
  exact (contDiffAt_id.add (R.comp _ T)).div_const _

def regularTraceLog (r0 w : ℂ) : ℂ := r0*exp w+r0⁻¹*exp (-w)

lemma regular_trace_log_eq (r0 w : ℂ) :
    regularTraceLog r0 w=r0*exp w+(r0*exp w)⁻¹ := by
  unfold regularTraceLog
  rw [mul_inv_rev,exp_neg]
  ring

lemma regular_trace_log_derivative (r0 : ℂ) :
    HasDerivAt (regularTraceLog r0) (r0-r0⁻¹) 0 := by
  have A := (Complex.hasDerivAt_exp (0:ℂ)).const_mul r0
  have B : HasDerivAt (fun w:ℂ=>exp (-w)) (-1) 0 := by
    simpa [Complex.exp_zero] using (Complex.hasDerivAt_exp (- (0:ℂ))).comp 0 (hasDerivAt_id 0).neg
  convert A.add (B.const_mul r0⁻¹) using 1
  · rfl
  · simp [Complex.exp_zero];ring

def complexMulLocalEquiv (q:ℂ) (hq:q≠0) : ℂ≃L[ℂ]ℂ :=
  (LinearEquiv.ofLinear
    { toFun:=fun z=>q*z
      map_add':=by intro x y;ring
      map_smul':=by intro c z;exact mul_left_comm .. }
    { toFun:=fun z=>q⁻¹*z
      map_add':=by intro x y;ring
      map_smul':=by intro c z;exact mul_left_comm .. }
    (by ext z;change q⁻¹*(q*z)=z;rw [←mul_assoc,inv_mul_cancel₀ hq,one_mul])
    (by ext z;change q*(q⁻¹*z)=z;rw [←mul_assoc,mul_inv_cancel₀ hq,one_mul])).toContinuousLinearEquiv

theorem regular_trace_local_chart (r0 : ℂ) (h0:r0≠0) (hr:r0^2≠1) :
    ∃e:OpenPartialHomeomorph ℂ ℂ,
      (e:ℂ→ℂ)=regularTraceLog r0 ∧ 0∈e.source ∧
      ContDiffAt ℂ ⊤ e.symm (regularTraceLog r0 0) := by
  let q:=r0-r0⁻¹
  have qn:q≠0 := ClosedTransport.trace_regular_differential_nonzero r0 h0 hr
  let L:=complexMulLocalEquiv q qn
  have hf:ContDiffAt ℂ ⊤ (regularTraceLog r0) 0 := by unfold regularTraceLog;fun_prop
  have hD:HasFDerivAt (regularTraceLog r0) (L:ℂ→L[ℂ]ℂ) 0 := by
    convert (regular_trace_log_derivative r0).hasFDerivAt using 1
    ext z
    simp [complexMulLocalEquiv,q,mul_comm]
  let e:=hf.toOpenPartialHomeomorph (regularTraceLog r0) hD (by simp)
  refine ⟨e,rfl,ContDiffAt.mem_toOpenPartialHomeomorph_source hf _ (by simp),?_⟩
  exact hf.to_localInverse hD (by simp)

def logPhaseEigen (r0:ℂ) (γ u v:ℝ) : ℂ :=
  r0*exp (↑u+↑(v-γ*u)*I)

def eigenReturn (γ:ℝ) (r:ℂ) : ℂ := exp (↑(γ*Real.log ‖r‖)*I)*unitValue r

theorem eigen_phase_chart_shift (r0:ℂ) (h0:r0≠0) (γ u v:ℝ) :
    eigenReturn γ (logPhaseEigen r0 γ u v)=eigenReturn γ r0*exp (↑v*I) := by
  have rpos:=norm_pos_iff.mpr h0
  have nr:‖logPhaseEigen r0 γ u v‖=‖r0‖*Real.exp u := by
    unfold logPhaseEigen
    rw [norm_mul,norm_exp]
    simp
  have L:Real.log ‖logPhaseEigen r0 γ u v‖=Real.log ‖r0‖+u := by
    rw [nr,Real.log_mul rpos.ne' (Real.exp_ne_zero u),Real.log_exp]
  unfold eigenReturn unitValue
  rw [L,nr]
  push_cast
  unfold logPhaseEigen
  rw [exp_add]
  have E:exp (↑u:ℂ)=↑(Real.exp u) := exp_ofReal _
  rw [E]
  have rn: (‖r0‖:ℂ)≠0 := ofReal_ne_zero.mpr rpos.ne'
  have en: (Real.exp u:ℂ)≠0 := ofReal_ne_zero.mpr (Real.exp_ne_zero u)
  have phase : exp (↑(γ*(Real.log ‖r0‖+u))*I)*exp (↑(v-γ*u)*I)=
      exp (↑(γ*Real.log ‖r0‖)*I)*exp (↑v*I) := by
    rw [←exp_add,←exp_add]
    congr 1
    push_cast
    ring
  field_simp [rn,en]
  linear_combination (r0*↑(Real.exp u))*phase

#print axioms near_root_square
#print axioms near_root_contDiffAt
#print axioms regular_trace_local_chart
#print axioms eigen_phase_chart_shift
end
end LQG.SpinFoam.Melon
