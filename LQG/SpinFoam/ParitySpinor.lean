import LQG.SpinFoam.CriticalRapidity
import LQG.SpinFoam.CoherentHomogeneity

/-! Construct the unintegrated CP¹ spinor at the parity-related Lorentzian
critical point. BDFHP Sect. 5.4.2; the checked spinor, not just its
eliminated relation, reconstructs the reciprocal individual norm ratio. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def parityFrame (X : Frame) : Frame :=
  ⟨(X⁻¹).val.conjTranspose,by rw [Matrix.det_conjTranspose,(X⁻¹).property,star_one]⟩
theorem parity_transport (X : Frame) (z : Spinor) :
    transport (parityFrame X) z=act (X⁻¹).val z := by
  apply Prod.ext <;> simp [parityFrame,transport,act,Matrix.conjTranspose_apply]
theorem parity_act (X : Frame) (z : Spinor) :
    act (parityFrame X).val z=transport X⁻¹ z := by
  apply Prod.ext <;> simp [parityFrame,transport,act,Matrix.conjTranspose_apply]

def dualSpinor (X : Frame) (z : Spinor) : Spinor :=
  scale (↑((sizeSq (transport X z))⁻¹):ℂ) (act X.val (transport X z))

theorem tangentGap_eq_iff (X Y : Frame) (z : Spinor) :
    (∀ w,tangentGap X Y z w=0) ↔ dualSpinor X z=dualSpinor Y z := by
  constructor
  · exact critical_covector
  · intro h w
    have hh := congrArg (fun v => herm v w) h
    simp only [dualSpinor,herm_scale_left,ofReal_inv,map_inv₀,conj_ofReal] at hh
    unfold tangentGap covSlope
    rw [sub_eq_zero]
    simpa only [herm_adjoint_transport,div_eq_mul_inv,mul_comm] using hh.symm

theorem dual_transport (X : Frame) (z : Spinor) :
    transport (parityFrame X) (dualSpinor X z)=
      scale (↑((sizeSq (transport X z))⁻¹):ℂ) (transport X z) := by
  rw [parity_transport,dualSpinor,act_scale,←act_mul_frame,inv_mul_cancel]
  congr 1
  apply Prod.ext <;> simp [act]

theorem dual_length (X : Frame) {z : Spinor} (hz : z≠(0,0)) :
    sizeSq (transport (parityFrame X) (dualSpinor X z))=(sizeSq (transport X z))⁻¹ := by
  rw [dual_transport,sizeSq_scale,normSq_ofReal]
  have hp := (sizeSq_pos (transport_ne_zero X hz)).ne'
  field_simp

theorem dualSpinor_ne (X : Frame) {z : Spinor} (hz : z≠(0,0)) : dualSpinor X z≠(0,0) := by
  intro h
  have H := dual_length X hz
  have z0 : sizeSq (transport (parityFrame X) (0,0))=0 := by simp [transport,sizeSq]
  rw [h,z0] at H
  exact (inv_pos.mpr (sizeSq_pos (transport_ne_zero X hz))).ne' H.symm

theorem dual_twice (X : Frame) {z : Spinor} (hz : z≠(0,0)) :
    dualSpinor (parityFrame X) (dualSpinor X z)=z := by
  change scale (↑((sizeSq (transport (parityFrame X) (dualSpinor X z)))⁻¹):ℂ)
    (act (parityFrame X).val (transport (parityFrame X) (dualSpinor X z)))=z
  rw [dual_length X hz,inv_inv,dual_transport,act_scale,parity_act,←transport_mul_frame,mul_inv_cancel]
  have hn : (sizeSq (transport X z):ℂ)≠0 := by exact_mod_cast (sizeSq_pos (transport_ne_zero X hz)).ne'
  have e : transport 1 z=z := by apply Prod.ext <;> simp [transport]
  rw [e]
  apply Prod.ext <;> simp [scale,ofReal_inv,←mul_assoc,hn]

theorem dual_stationary (X Y : Frame) {z : Spinor} (hz : z≠(0,0))
    (h : ∀ w,tangentGap X Y z w=0) :
    ∀ w,tangentGap (parityFrame X) (parityFrame Y) (dualSpinor X z) w=0 := by
  have he := (tangentGap_eq_iff X Y z).mp h
  apply (tangentGap_eq_iff ..).mpr
  calc
    _ = z := dual_twice X hz
    _ = dualSpinor (parityFrame Y) (dualSpinor Y z) := (dual_twice Y hz).symm
    _ = _ := by rw [he]

theorem dual_log_opposite (X Y : Frame) {z : Spinor} (hz : z≠(0,0))
    (h : ∀ w,tangentGap X Y z w=0) :
    Real.log (sizeSq (transport (parityFrame Y) (dualSpinor X z))/
      sizeSq (transport (parityFrame X) (dualSpinor X z))) =
      -Real.log (sizeSq (transport Y z)/sizeSq (transport X z)) := by
  have he := (tangentGap_eq_iff X Y z).mp h
  rw [dual_length X hz,he,dual_length Y hz,inv_div_inv,←inv_div,Real.log_inv]

theorem positive_spinFraction (xi z : Spinor) (r : ℝ) (hr : 0<r) :
    spinFraction xi (scale (r:ℂ) z)=spinFraction xi z := by
  have h : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [fraction_homogeneous h,norm_real,Real.norm_of_nonneg hr.le,div_self h,one_mul]

theorem fraction_angular (a b xi eta : Spinor) :
    conj (spinFraction xi a) * spinFraction (antipode eta) b = angular a b xi eta := by
  unfold spinFraction angular
  rw [map_div₀,conj_ofReal,←herm_swap,div_mul_div_comm,Real.sqrt_mul (sizeSq_nonneg _),ofReal_mul]

theorem dual_angular_same (X Y : Frame) {z : Spinor} (hz : z≠(0,0))
    (h : ∀ w,tangentGap X Y z w=0) (xi eta : Spinor) :
    angular (transport (parityFrame X) (dualSpinor X z)) (transport (parityFrame Y) (dualSpinor X z)) xi eta =
      angular (transport X z) (transport Y z) xi eta := by
  have he := (tangentGap_eq_iff X Y z).mp h
  rw [dual_transport X,he,dual_transport Y,←fraction_angular,←fraction_angular,
    positive_spinFraction _ _ _ (inv_pos.mpr (sizeSq_pos (transport_ne_zero X hz))),
    positive_spinFraction _ _ _ (inv_pos.mpr (sizeSq_pos (transport_ne_zero Y hz)))]

#print axioms dual_stationary
#print axioms dual_log_opposite
#print axioms dual_angular_same
end
end LQG.SpinFoam
