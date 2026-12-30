import LQG.SpinFoam.HermitianNormals
import LQG.SpinFoam.ParitySpinor

/-! Converse construction of the projective critical point, given actual
Lorentzian frames and a chosen root of the 2×2 characteristic equation.
Boundary rays are thereby constructed, not assumed. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate Matrix
noncomputable section

theorem kernel_of_det_zero (M : Mat2) (hd : M.det=0) :
    ∃ z : Spinor,z≠(0,0) ∧ act M z=(0,0) := by
  rw [det_fin_two] at hd
  by_cases h₀ : M 0 0 ≠0 ∨ M 0 1≠0
  · refine ⟨(-M 0 1,M 0 0),?_,?_⟩
    · intro hh
      rcases h₀ with h|h
      · exact h (congrArg Prod.snd hh)
      · exact h (neg_eq_zero.mp (congrArg Prod.fst hh))
    · apply Prod.ext
      · change M 0 0*(-M 0 1)+M 0 1*M 0 0=0;ring
      · change M 1 0*(-M 0 1)+M 1 1*M 0 0=0;linear_combination hd
  · obtain ⟨ha,hb⟩ := not_or.mp h₀
    simp only [not_not] at ha hb
    by_cases h₁ : M 1 0≠0 ∨ M 1 1≠0
    · refine ⟨(-M 1 1,M 1 0),?_,?_⟩
      · intro hh;rcases h₁ with h|h
        · exact h (congrArg Prod.snd hh)
        · exact h (neg_eq_zero.mp (congrArg Prod.fst hh))
      · apply Prod.ext <;> simp [act,ha,hb] <;> ring
    · obtain ⟨hc,hd⟩ := not_or.mp h₁
      simp only [not_not] at hc hd
      exact ⟨(1,0),by simp,by simp [act,ha,hc]⟩

theorem eigen_of_characteristic (Q : Mat2) (r : ℂ) (hc : r^2-Q.trace*r+Q.det=0) :
    ∃ a : Spinor,a≠(0,0) ∧ act Q a=scale r a := by
  have hd : (Q-r • (1:Mat2)).det=0 := by
    simp only [det_fin_two,trace_fin_two,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 2)≠1),
      Matrix.one_apply_ne (by decide : (1:Fin 2)≠0),mul_zero,mul_one,sub_zero] at hc ⊢
    linear_combination hc
  obtain ⟨a,ha,HE⟩ := kernel_of_det_zero _ hd
  refine ⟨a,ha,?_⟩
  have HM : Q-r • (1:Mat2)=(1:ℂ) • Q+(-r) • (1:Mat2) := by simp [sub_eq_add_neg]
  rw [HM,action_lin,unit_action] at HE
  apply Prod.ext
  · have h := congrArg Prod.fst HE
    simp [scale] at h ⊢
    linear_combination h
  · have h := congrArg Prod.snd HE
    simp [scale] at h ⊢
    linear_combination h

theorem transported_eigen_length (G : Frame) (a : Spinor) {r : ℝ}
    (he : act (boostGram G) a=scale (r:ℂ) a) : sizeSq (transport G a)=r*sizeSq a := by
  have h := herm_adjoint_transport G (transport G a) a
  rw [herm_self_size,←boostGram_action,he,herm_scale_left,conj_ofReal,herm_self_size,←ofReal_mul] at h
  exact ofReal_inj.mp h

theorem stationary_from_eigen {X Y : Frame} {z : Spinor} (hz : z≠(0,0)) {r : ℝ} (hr : 0<r)
    (he : act (boostGram (X⁻¹*Y)) (transport X z)=scale (r:ℂ) (transport X z)) :
    sizeSq (transport Y z)/sizeSq (transport X z)=r ∧ ∀ w,tangentGap X Y z w=0 := by
  have tr : transport (X⁻¹*Y) (transport X z)=transport Y z := by rw [←transport_mul_frame,mul_inv_cancel_left]
  have hB := transported_eigen_length _ _ he
  rw [tr] at hB
  obtain hn := (sizeSq_pos (transport_ne_zero X hz)).ne'
  constructor
  · rw [hB,mul_div_cancel_right₀ _ hn]
  · apply (tangentGap_eq_iff X Y z).mpr
    rw [boostGram_action,tr] at he
    have hYX := congrArg (act X.val) he
    simp only [←act_mul_frame,mul_inv_cancel_left,act_scale] at hYX
    unfold dualSpinor
    rw [hYX,hB]
    have hc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    apply Prod.ext <;> simp [scale,ofReal_inv,ofReal_mul,←mul_assoc,hc]

def unitRay (z : Spinor) : Spinor := scale (↑((Real.sqrt (sizeSq z))⁻¹):ℂ) z

theorem unitRay_norm {z : Spinor} (hz : z≠(0,0)) : sizeSq (unitRay z)=1 := by
  rw [unitRay,sizeSq_scale,normSq_ofReal,←sq,inv_pow]
  rw [Real.sq_sqrt (sizeSq_nonneg _),inv_mul_cancel₀ (sizeSq_pos hz).ne']

def reverseRay (z : Spinor) : Spinor := (conj z.2,-conj z.1)
theorem reverse_of_anti (z : Spinor) : antipode (reverseRay z)=z := by simp [antipode,reverseRay]
theorem reverse_is_unit {z : Spinor} (hz : sizeSq z=1) : sizeSq (reverseRay z)=1 := by
  rw [←sizeSq_antipode,reverse_of_anti,hz]

/-- The only geometric input is a positive eigenvalue selected from the
trace. The theorem constructs the CP¹ variable, unit source and target
spinors, the exact modulus maximum and all projective first variations. -/
theorem geometric_face_exists (X Y : Frame) (r : ℝ) (hr : 0<r)
    (ht : (boostGram (X⁻¹*Y)).trace=(r:ℂ)+(r:ℂ)⁻¹) :
    ∃ z xi eta : Spinor,z≠(0,0) ∧ sizeSq xi=1 ∧ sizeSq eta=1 ∧
      lorentzRatio X Y z xi eta=1 ∧ sizeSq (transport Y z)/sizeSq (transport X z)=r ∧
      (∀ w,tangentGap X Y z w=0) ∧ xi=unitRay (transport X z) ∧ eta=reverseRay (unitRay (transport Y z)) := by
  have hn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  obtain ⟨a,ha,he⟩ := eigen_of_characteristic (boostGram (X⁻¹*Y)) (r:ℂ) (by rw [ht,boostGram_det];field_simp;ring)
  let z := transport X⁻¹ a
  have hz := transport_ne_zero X⁻¹ ha
  have hA : transport X z=a := by
    dsimp [z];rw [←transport_mul_frame,inv_mul_cancel]
    apply Prod.ext <;> simp [transport]
  have hray := stationary_from_eigen (X:=X) (Y:=Y) (z:=z) hz hr (by rw [hA];exact he)
  have hx := unitRay_norm (transport_ne_zero X hz)
  have hy := reverse_is_unit (unitRay_norm (transport_ne_zero Y hz))
  refine ⟨z,unitRay (transport X z),reverseRay (unitRay (transport Y z)),hz,hx,hy,?_,hray.1,hray.2,rfl,rfl⟩
  apply (saturated_iff_aligned X Y hz hx hy).mpr
  exact ⟨⟨_,rfl⟩,⟨_,reverse_of_anti _⟩⟩

#print axioms stationary_from_eigen
#print axioms geometric_face_exists
end
end LQG.SpinFoam
