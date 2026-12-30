import LQG.Continuum.EPRLNativeFixedAreaPinning
namespace LQG.Continuum.EPRLNativeFixedAreaInverse
noncomputable section
open Matrix Complex Finset
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Operator
set_option maxRecDepth 3000
set_option maxHeartbeats 200000


def zeroExtend (z:SpinShape) : FullVector := Sum.elim (fun _=>0) z
def restrict (v:FullVector) : SpinShape := fun i=>v (.inr i)
def pin (v:FullVector) : Selected := fun i=>v (.inl i)
def restrictHessian (Q:FullHessian) : Hessian := fun i j=>Q (.inr i) (.inr j)
def fullNegativeHermitian (Q:FullHessian) (z:FullVector) : ℝ :=
  -((∑ i:FullSlots,conj (z i)*(Q*ᵥz) i).re)

theorem restriction_mulVec (Q:FullHessian) (z:SpinShape) :
    restrict (Q*ᵥzeroExtend z)=restrictHessian Q*ᵥz := by
  funext i
  change (∑ j:FullSlots,Q (.inr i) j*zeroExtend z j)=∑ j:Slots,Q (.inr i) (.inr j)*z j
  rw [Fintype.sum_sum_type]
  simp only [zeroExtend,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add]

theorem restriction_loss_exact (Q:FullHessian) (z:SpinShape) :
    fullNegativeHermitian Q (zeroExtend z)=negativeHermitian (restrictHessian Q) z := by
  have h := restriction_mulVec Q z
  unfold fullNegativeHermitian negativeHermitian
  simp only [Fintype.sum_sum_type,zeroExtend,Sum.elim_inl,Sum.elim_inr,map_zero,zero_mul,sum_const_zero,zero_add]
  have he : (∑ i:Slots,conj (z i)*(Q*ᵥzeroExtend z) (.inr i)) =
      ∑ i:Slots,conj (z i)*(restrictHessian Q*ᵥz) i := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v:ℂ => conj (z i)*v) (congrFun h i)
  simp only [Fintype.sum_sum_type,zeroExtend] at he
  rw [he]

/-- Full physical real-loss nullspace reconstruction and exact actual
selected row identification imply the five-dimensional optical image
of the literal restricted 340 block. The pin map is proven injective
here, not taken as a separate physical hypothesis. -/
theorem actual_restricted_metric_loss (q:Torus) (Q:FullHessian)
    (J:Selected→Rods→FullVector)
    (fullLoss:∀ z,fullNegativeHermitian Q z=0→∃ p x,z=J p x)
    (actualPin:∀ p x,pin (J p x)=actualPinnedReadout q p)
    (z:SpinShape) (hz:negativeHermitian (restrictHessian Q) z=0) :
    ∃ x,z=restrict (J 0 x) := by
  obtain ⟨p,x,hJ⟩:=fullLoss (zeroExtend z) ((restriction_loss_exact Q z).trans hz)
  have hp : actualPinnedReadout q p=0 := by
    rw [←actualPin p x,←hJ]
    rfl
  have pzero:=actual_pinned_zero q p hp
  exact ⟨x,by rw [←pzero,←hJ]; rfl⟩

theorem actual_pinned_readout_zero (q:Torus) : actualPinnedReadout q 0=0 := by
  have he : selectedLocal q 0=0 := by funext i; simp [selectedLocal]
  funext i
  simp [actualPinnedReadout,he]

/-- Literal 340-slot uniform inverse derived from the native global
350-slot Schur family. Only the full model's reconstructed loss and
its differentiated area-angle row identity remain as upstream physical
facts. The reduced fixed-area kernel, rank, and inverse are deductions. -/
theorem actual_full_to_fixed_area_uniform_inverse (gamma:ℝ) (hg:gamma≠0)
    (Q:Torus→FullHessian) (J:Torus→Selected→Rods→FullVector)
    (hQ:Continuous Q)
    (fullLoss:∀ q z,fullNegativeHermitian (Q q) z=0→∃ p x,z=J q p x)
    (actualPin:∀ q p x,pin (J q p x)=actualPinnedReadout q p)
    (geometricRow:∀ q x,restrict (Q q*ᵥJ q 0 x)=(Complex.I*(gamma:ℂ))•actualSource q x)
    (hJ0:∀ q,J q 0 0=0) :
    (∀ q,IsUnit (restrictHessian (Q q))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (Q q))⁻¹‖≤C := by
  have hE : ∀ q x,zeroExtend (restrict (J q 0 x))=J q 0 x := by
    intro q x
    funext i
    cases i with
    | inl i=>
      have hp:=congrFun ((actualPin q 0 x).trans (actual_pinned_readout_zero q)) i
      exact hp.symm
    | inr i=>rfl
  have hc : Continuous (fun q=>restrictHessian (Q q)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply (Sum.inr j)).comp ((continuous_apply (Sum.inr i)).comp hQ)
  have hG(q:Torus)(x:Rods) : restrictHessian (Q q)*ᵥrestrict (J q 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x := by
    rw [←restriction_mulVec,hE]
    exact geometricRow q x
  exact fixed_area_uniform_matrix_inverse gamma hg (fun q=>restrictHessian (Q q))
    (fun q x=>restrict (J q 0 x)) hc
    (fun q=>actual_restricted_metric_loss q (Q q) (J q) (fullLoss q) (actualPin q))
    hG (fun q=>by rw [hJ0];rfl)

#print axioms actual_full_to_fixed_area_uniform_inverse
#print axioms restriction_loss_exact
#print axioms actual_restricted_metric_loss
end
end LQG.Continuum.EPRLNativeFixedAreaInverse
