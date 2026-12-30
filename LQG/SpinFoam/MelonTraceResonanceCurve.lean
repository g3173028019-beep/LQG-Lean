import LQG.SpinFoam.MelonRepeatedRootPhysicalPhase
import LQG.SpinFoam.MelonTraceCoordinateInversion
import LQG.SpinFoam.MelonPhaseLiftFiber

/-! The full seven-cycle pole intersection constrains the six genuine
relative Lorentz traces to real one-parameter logarithmic-spiral
curves in ℂ. This follows from the actual boost-twist eigenphase,
not from an independent choice of twist and rapidity. It suggests
a real codimension-six generic frame condition; codimension/measure
itself is not claimed in this source. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def resonantEigenvalue (γ ℓ : ℝ) (s : ℂ) : ℂ :=
  s*exp (↑ℓ-↑(γ*ℓ)*I)

def resonantTrace (γ ℓ : ℝ) (s : ℂ) : ℂ :=
  resonantEigenvalue γ ℓ s+(resonantEigenvalue γ ℓ s)⁻¹

lemma physical_eigen_trace {x : XY} {e : Internal} (W : EndpointMatch x e) :
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=
      loopEigenvalue W+(loopEigenvalue W)⁻¹ := by
  let r:=loopEigenvalue W
  let M:=closedMatrix (relativeFaceHolonomy x e)
  have rn:r≠0 := div_ne_zero W.μ_ne W.λ_ne
  have H:=ClosedTransport.eigenvalue_satisfies_characteristic M (chart (x.1.2 e)) r
    (chart_ne _) (physical_loop_eigen W)
  rw [closed_matrix_det] at H
  change ClosedTransport.tr M=r+r⁻¹
  apply (mul_right_cancel₀ rn)
  rw [add_mul,inv_mul_cancel₀ rn,←pow_two]
  linear_combination -H

theorem eigenphase_spiral (γ : ℝ) {x : XY} {e : Internal} (W : EndpointMatch x e)
    (s : ℂ) (hs : returnPhase γ x e=s) :
    loopEigenvalue W=resonantEigenvalue γ (Real.log ‖loopEigenvalue W‖) s := by
  let r:=loopEigenvalue W
  have rn:r≠0 := div_ne_zero W.μ_ne W.λ_ne
  have rpos:0<‖r‖ := norm_pos_iff.mpr rn
  have H:=reduced_face_eigen_phase γ W
  rw [hs] at H
  change s=exp (↑(γ*Real.log ‖r‖)*I)*unitValue r at H
  unfold unitValue at H
  unfold resonantEigenvalue
  change r=s*exp (↑(Real.log ‖r‖)-↑(γ*Real.log ‖r‖)*I)
  rw [H,sub_eq_add_neg,exp_add,exp_ofReal,Real.exp_log rpos,exp_neg]
  have N:(‖r‖:ℂ)≠0 := ofReal_ne_zero.mpr rpos.ne'
  field_simp [N,exp_ne_zero]
  ring

theorem saturated_sign_trace_curve (γ : ℝ) (x : XY) (e : Internal)
    (s : ℂ) (hs : returnPhase γ x e=s) (h1 : ‖s‖=1) :
    ∃ℓ:ℝ,ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=resonantTrace γ ℓ s := by
  obtain ⟨W⟩:=saturated_endpoint_match γ x e (by rw [hs];exact h1)
  refine ⟨Real.log ‖loopEigenvalue W‖,?_⟩
  rw [physical_eigen_trace W,resonantTrace]
  rw [←eigenphase_spiral γ W s hs]

theorem full_cycle_trace_curves (γ : ℝ) (x : XY)
    (h : allCycleResonance (physicalPhaseLabels γ x)) :
    ∀e:Internal,∃ℓ:ℝ,∃s:ℂ,s^2=1 ∧
      ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=resonantTrace γ ℓ s := by
  have E:=cycle_edge_squares _ h
  have hs (e : Internal) : (returnPhase γ x e)^2=1 := by
    fin_cases e <;> simp_all [physicalPhaseLabels]
  intro e
  let s:=returnPhase γ x e
  have unit : ‖s‖=1 := by
    have H:=congrArg norm (hs e)
    rw [norm_pow,norm_one] at H
    nlinarith [norm_nonneg s,sq_nonneg (‖s‖-1)]
  obtain ⟨ℓ,L⟩:=saturated_sign_trace_curve γ x e s rfl unit
  exact ⟨ℓ,s,hs e,L⟩

/-- Realize an arbitrary generic six-trace target by genuine complex
determinant-one frames; the algebraic constructor is checked in
core Lean. This does not select the CP¹ rays or impose stationarity. -/
def frameFromClosedMatrix (M : ClosedTransport.Mat ℂ)
    (h : ClosedTransport.det M=1) : Frame :=
  ⟨!![conj M.a,conj M.c;conj M.b,conj M.d],by
    rw [Matrix.det_fin_two]
    have E:=congrArg (fun z:ℂ=>conj z) h
    simp [ClosedTransport.det,map_sub,map_mul] at E ⊢
    linear_combination E⟩

lemma frame_from_closed_exact (M : ClosedTransport.Mat ℂ) (h : ClosedTransport.det M=1) :
    closedMatrix (frameFromClosedMatrix M h)=M := by
  apply ClosedTransport.mat_ext <;> simp [closedMatrix,frameFromClosedMatrix,conj_conj]

theorem complex_six_trace_realization (a b c p q r : ℂ)
    (hA : ClosedTransport.firstPivot a≠0)
    (hAB : ClosedTransport.firstPivot a*ClosedTransport.halfGramDiagonal b-
      (ClosedTransport.halfGramOffdiag a b p)^2≠0) :
    ∃A B C:Frame,ClosedTransport.tr (closedMatrix A)=a ∧
      ClosedTransport.tr (closedMatrix B)=b ∧ ClosedTransport.tr (closedMatrix C)=c ∧
      ClosedTransport.tr (closedMatrix (A*B⁻¹))=p ∧
      ClosedTransport.tr (closedMatrix (C*A⁻¹))=q ∧
      ClosedTransport.tr (closedMatrix (B*C⁻¹))=r := by
  obtain ⟨A,B,C,DA,DB,DC,TA,TB,TC,AB,CA,BC⟩ :=
    ClosedTransport.six_trace_generic_surjectivity I a b c p q r I_sq (by norm_num)
      (fun z=>IsAlgClosed.exists_pow_nat_eq z (by decide : 0<2)) hA hAB
  refine ⟨frameFromClosedMatrix A DA,frameFromClosedMatrix B DB,frameFromClosedMatrix C DC,?_,?_,?_,?_,?_,?_⟩
  · simpa only [frame_from_closed_exact] using TA
  · simpa only [frame_from_closed_exact] using TB
  · simpa only [frame_from_closed_exact] using TC
  · rw [closed_matrix_product_reverse,closed_matrix_inverse,frame_from_closed_exact,
      frame_from_closed_exact,ClosedTransport.trace_product_swap]
    exact AB
  · rw [closed_matrix_product_reverse,closed_matrix_inverse,frame_from_closed_exact,
      frame_from_closed_exact,ClosedTransport.trace_product_swap]
    exact CA
  · rw [closed_matrix_product_reverse,closed_matrix_inverse,frame_from_closed_exact,
      frame_from_closed_exact,ClosedTransport.trace_product_swap]
    exact BC

#print axioms physical_eigen_trace
#print axioms eigenphase_spiral
#print axioms full_cycle_trace_curves
#print axioms complex_six_trace_realization
end
end LQG.SpinFoam.Melon
