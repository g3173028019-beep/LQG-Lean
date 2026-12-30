import LQG.SpinFoam.ReggeFaceReduction

/-! Gauge- and phase-invariant form of the integrated face asymptotic at
any Lorentzian stationary wedge: the oscillatory phase used to demodulate is
computed from the genuine (unintegrated) critical kernel itself. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def relativeLog (X Y:Frame) (z:Spinor):ℝ:=Real.log (sizeSq (transport Y z)/sizeSq (transport X z))

theorem singular_phase {X Y:Frame} {z ξ η:Spinor} (hz:z≠(0,0))
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (sat:lorentzRatio X Y z ξ η=1)
    {s:ℂ} (hs:s≠0) (hg:act (X⁻¹*Y).val (antipode η)=scale s ξ)
    (ht:transport (X⁻¹*Y) ξ=scale (conj s) (antipode η)) :
    signedBoost s=relativeLog X Y z ∧ angular (transport X z) (transport Y z) ξ η=axialTwist s := by
  let A:=sizeSq (transport X z)
  let B:=sizeSq (transport Y z)
  have hA:0<A:=sizeSq_pos (transport_ne_zero X hz)
  have hB:0<B:=sizeSq_pos (transport_ne_zero Y hz)
  have T : transport (X⁻¹*Y) (transport X z)=transport Y z := by rw [←transport_mul_frame,mul_inv_cancel_left]
  obtain ⟨⟨c,hc⟩,_⟩:=(saturated_iff_aligned X Y hz hξ hη).mp sat
  have C : normSq c*A=1:=by rw [←hξ,hc];exact (sizeSq_scale ..).symm
  have S : normSq c*B=normSq s := by
    have HH:=congrArg sizeSq ht
    rw [hc,transport_scale,T,sizeSq_scale,sizeSq_scale,sizeSq_antipode,hη,mul_one,normSq_conj] at HH
    exact HH
  have Brel : normSq s*A=B := by nlinarith [congrArg (fun t:ℝ=>B*t) C,congrArg (fun t:ℝ=>t*A) S]
  have hh:herm (antipode η) (transport Y z)=conj s*herm ξ (transport X z) := by
    rw [←T,herm_adjoint_transport,hg,herm_scale_left]
  have proj : normSq (herm (transport X z) ξ)=A := by
    have H:=(projection_eq_one (transport_ne_zero X hz) hξ).mpr ⟨c,hc⟩
    exact (div_eq_one_iff_eq hA.ne').mp H
  have num : herm (transport X z) ξ*herm (antipode η) (transport Y z)=conj s*(A:ℂ) := by
    rw [hh,herm_swap ξ (transport X z),←proj,normSq_eq_conj_mul_self];ring
  have root : Real.sqrt (A*B)=A*‖s‖ := by
    rw [←Brel,normSq_eq_norm_sq,show A*(‖s‖^2*A)=(A*‖s‖)^2 by ring]
    exact Real.sqrt_sq (mul_nonneg hA.le (norm_nonneg _))
  constructor
  · exact congrArg Real.log ((eq_div_iff hA.ne').mpr Brel)
  · unfold angular axialTwist;rw [num];change (conj s*(A:ℂ))/(↑(Real.sqrt (A*B)):ℂ)=_
    rw [root,ofReal_mul]
    have a0:(A:ℂ)≠0:=ofReal_ne_zero.mpr hA.ne'
    field_simp

theorem stationary_face_asymptotic {X Y:Frame} {z ξ η:Spinor} (hz:z≠(0,0))
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (sat:lorentzRatio X Y z ξ η=1) (hg:∀ w,tangentGap X Y z w=0) (γ:ℝ) :
    Tendsto (fun n:ℕ=> (eprlIntegrand γ n X Y z ξ η)⁻¹*
      (coherentPhase γ*((n:ℂ)+1)*∫u:ℂ,chartDensity γ n X Y ξ η u)) atTop
      (𝓝 (coherentPhase γ*transmission γ (relativeLog X Y z))) := by
  obtain ⟨s,hs,actS,tranS⟩:=singular_pair hz hξ hη sat hg
  obtain ⟨hr,ha⟩:=singular_phase hz hξ hη sat hs actS tranS
  have h : axialTwist s≠0:=by intro H;have e:=twist_unit hs;rw [H,norm_zero] at e;norm_num at e
  have kernel (n:ℕ) : eprlIntegrand γ n X Y z ξ η=oscillation γ (signedBoost s) n*axialTwist s^n := by
    simp only [eprlIntegrand,coherentKernel,ha,oscillation,hr,relativeLog]
  rw [←hr]
  apply (weighted_axis_asymptotic γ (signedBoost s)).congr'
  exact Eventually.of_forall (fun n=>by dsimp only;rw [kernel,physical_face_reduction γ n X Y hξ hη hs actS tranS,fullAxis];field_simp [h,oscillation,Complex.exp_ne_zero] <;> ring)

#print axioms singular_phase
#print axioms stationary_face_asymptotic
end
end LQG.SpinFoam.Laplace
