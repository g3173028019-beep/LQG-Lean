import LQG.Continuum.EPRLNativeConcreteFixedArea
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block

/-! Exact local Schur mixed-direction argument of the original bulk
geometric pencil. Pure linear algebra used at the genuine physical
Hessian; the physical local metric rigidity is a separate input. -/
namespace LQG.Continuum.EPRLNativeSchurLossAlgebra
noncomputable section
open Matrix Finset Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def loss {I:Type*}[Fintype I](H:Matrix I I ℂ)(z:I→ℂ):ℝ :=
  -((star z ⬝ᵥ H*ᵥz).re)
def realLoss {I:Type*}[Fintype I](H:Matrix I I ℂ)(x:I→ℝ):ℝ:=
  -(∑ i:I,∑ j:I,x i*(H i j).re*x j)
def realVec {I:Type*}(x:I→ℝ):I→ℂ:=fun i=>(x i:ℂ)
def rePart {I:Type*}(z:I→ℂ):I→ℝ:=fun i=>(z i).re
def imPart {I:Type*}(z:I→ℂ):I→ℝ:=fun i=>(z i).im

theorem loss_complex_real_imag {I:Type*}[Fintype I](H:Matrix I I ℂ)
    (hS:∀ i j,H i j=H j i)(z:I→ℂ):
    loss H z=realLoss H (rePart z)+realLoss H (imPart z) := by
  unfold loss realLoss rePart imPart
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,Finset.mul_sum,Complex.re_sum]
  have he(i j:I): (conj (z i)*(H i j*z j)).re=
      (z i).re*(H i j).re*(z j).re+(z i).im*(H i j).re*(z j).im+
      (z i).im*(H i j).im*(z j).re-(z i).re*(H i j).im*(z j).im := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hEq : (∑ i:I,∑ j:I,(conj (z i)*(H i j*z j)).re) =
      ∑ i:I,∑ j:I,((z i).re*(H i j).re*(z j).re+(z i).im*(H i j).re*(z j).im+
        (z i).im*(H i j).im*(z j).re-(z i).re*(H i j).im*(z j).im) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact he i j
  rw [hEq]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hx : (∑ i:I,∑ j:I,(z i).im*(H i j).im*(z j).re)=
      ∑ i:I,∑ j:I,(z i).re*(H i j).im*(z j).im := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hS j i]
    ring
  rw [hx]
  ring

def negativeReal {I:Type*}(H:Matrix I I ℂ):Matrix I I ℝ:=fun i j=>-(H i j).re

theorem realLoss_as_matrix {I:Type*}[Fintype I](H:Matrix I I ℂ)(x:I→ℝ):
    star x ⬝ᵥ negativeReal H*ᵥx=realLoss H x := by
  unfold realLoss negativeReal
  simp [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realLoss_psd {I:Type*}[Fintype I](H:Matrix I I ℂ)
    (hS:∀ i j,H i j=H j i)(hn:∀x,0≤realLoss H x):
    (negativeReal H).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [negativeReal,hS j i]
  · intro x
    rw [realLoss_as_matrix]
    exact hn x

theorem realLoss_zero_row {I:Type*}[Fintype I](H:Matrix I I ℂ)
    (hS:∀ i j,H i j=H j i)(hn:∀x,0≤realLoss H x)(x:I→ℝ)
    (hx:realLoss H x=0):∀i,((H*ᵥrealVec x) i).re=0 := by
  have hp:=realLoss_psd H hS hn
  have h:=hp.dotProduct_mulVec_zero_iff.mp ((realLoss_as_matrix H x).trans hx)
  intro i
  have hi:=congrFun h i
  unfold negativeReal Matrix.mulVec dotProduct at hi
  simp only [neg_mul,Finset.sum_neg_distrib] at hi
  simp [Matrix.mulVec,dotProduct,realVec,Complex.re_sum,Complex.mul_re,neg_eq_zero.mp hi]

theorem complex_mulVec_decomp {I:Type*}[Fintype I](H:Matrix I I ℂ)(z:I→ℂ):
    H*ᵥz=(H*ᵥrealVec (rePart z))+Complex.I•(H*ᵥrealVec (imPart z)) := by
  have h : z=realVec (rePart z)+Complex.I•realVec (imPart z) := by
    funext i
    change z i=(z i).re+Complex.I*(z i).im
    rw [mul_comm Complex.I,Complex.re_add_im]
  conv_lhs=>rw [h]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]

/-- Zero real loss and zero actual complex internal row force both
real full variations into the physical zero-loss condition, with
both real and imaginary internal mixed rows zero individually. -/
theorem zero_loss_real_internal_rows {I U:Type*}[Fintype I](H:Matrix I I ℂ)
    (hS:∀ i j,H i j=H j i)(hn:∀x,0≤realLoss H x)(z:I→ℂ)(h0:loss H z=0)
    (idx:U→I)(hU:∀ u,(H*ᵥz) (idx u)=0) :
    realLoss H (rePart z)=0 ∧ realLoss H (imPart z)=0 ∧
    (∀ u,(H*ᵥrealVec (rePart z)) (idx u)=0) ∧
    (∀ u,(H*ᵥrealVec (imPart z)) (idx u)=0) := by
  rw [loss_complex_real_imag H hS] at h0
  have hRe:realLoss H (rePart z)=0:=by linarith [hn (rePart z),hn (imPart z)]
  have hIm:realLoss H (imPart z)=0:=by linarith [hn (rePart z),hn (imPart z)]
  have r:=realLoss_zero_row H hS hn (rePart z) hRe
  have s:=realLoss_zero_row H hS hn (imPart z) hIm
  refine ⟨hRe,hIm,?_,?_⟩
  · intro u
    have h:=hU u
    rw [complex_mulVec_decomp] at h
    have hI:=congrArg Complex.im h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_im,Complex.mul_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero,Complex.zero_im,s] at hI
    exact Complex.ext (r _) hI
  · intro u
    have h:=hU u
    rw [complex_mulVec_decomp] at h
    have hR:=congrArg Complex.re h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Complex.zero_re,r,zero_add] at hR
    exact Complex.ext (s _) (neg_eq_zero.mp hR)

section Schur
variable {U B:Type*}[Fintype U][Fintype B][DecidableEq U]

def schur (A:Matrix U U ℂ)(P:Matrix U B ℂ)(R:Matrix B U ℂ)(D:Matrix B B ℂ) := D-R*A⁻¹*P
def lift (A:Matrix U U ℂ)(P:Matrix U B ℂ)(b:B→ℂ):U⊕B→ℂ :=
  Sum.elim (-(A⁻¹*ᵥ(P*ᵥb))) b

theorem stationary_lift_rows (A:Matrix U U ℂ)(P:Matrix U B ℂ)(R:Matrix B U ℂ)(D:Matrix B B ℂ)
    (hA:IsUnit A)(b:B→ℂ):
    fromBlocks A P R D*ᵥlift A P b=Sum.elim (fun _=>0) (schur A P R D*ᵥb) := by
  rw [Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i=>
    change (A*ᵥ(-(A⁻¹*ᵥ(P*ᵥb)))+P*ᵥb) i=0
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA),Matrix.one_mulVec]
    simp
  | inr i=>
    change (R*ᵥ(-(A⁻¹*ᵥ(P*ᵥb)))+D*ᵥb) i=(schur A P R D*ᵥb) i
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,schur,Matrix.sub_mulVec]
    simp [sub_eq_add_neg,add_comm]

theorem stationary_lift_loss (A:Matrix U U ℂ)(P:Matrix U B ℂ)(R:Matrix B U ℂ)(D:Matrix B B ℂ)
    (hA:IsUnit A)(b:B→ℂ):loss (fromBlocks A P R D) (lift A P b)=loss (schur A P R D) b := by
  unfold loss
  rw [stationary_lift_rows A P R D hA]
  simp [dotProduct,Fintype.sum_sum_type,lift]

/-- Exact positive-loss reduced Schur lemma on the full physical
internal+boundary Hessian. A zero is two real full loss-zero
variations with all their actual internal rows zero. -/
theorem original_schur_loss_reduction (A:Matrix U U ℂ)(P:Matrix U B ℂ)(R:Matrix B U ℂ)(D:Matrix B B ℂ)
    (hA:IsUnit A)
    (hS:∀ i j,fromBlocks A P R D i j=fromBlocks A P R D j i)
    (hn:∀x,0≤realLoss (fromBlocks A P R D) x) (b:B→ℂ):
    0≤loss (schur A P R D) b ∧
    (loss (schur A P R D) b=0→
      realLoss (fromBlocks A P R D) (rePart (lift A P b))=0 ∧
      realLoss (fromBlocks A P R D) (imPart (lift A P b))=0 ∧
      (∀ i:U,(fromBlocks A P R D*ᵥrealVec (rePart (lift A P b))) (.inl i)=0) ∧
      (∀ i:U,(fromBlocks A P R D*ᵥrealVec (imPart (lift A P b))) (.inl i)=0)) := by
  have hL:=stationary_lift_loss A P R D hA b
  have hn' : 0≤loss (fromBlocks A P R D) (lift A P b):=by
    rw [loss_complex_real_imag _ hS]
    exact add_nonneg (hn _) (hn _)
  refine ⟨hL ▸ hn',?_⟩
  intro hz
  exact zero_loss_real_internal_rows _ hS hn _ (hL.trans hz) Sum.inl
    (fun i=>by rw [stationary_lift_rows A P R D hA];rfl)
end Schur

#print axioms original_schur_loss_reduction
end
end LQG.Continuum.EPRLNativeSchurLossAlgebra
