import LQG.Continuum.EPRLNativeFullChart
import LQG.Continuum.EPRLNativeFullSchurInverse

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFixedAreaInverse
open Complex Finset Matrix Module
open scoped BigOperators Matrix Matrix.Norms.Operator
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

def fullBlock (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ) :
    Matrix (Fin 44⊕LocalSlot) (Fin 44⊕LocalSlot) ℂ :=
  fromBlocks (fullHuu S B f gamma) (fullHub S B f gamma) (fullHbu S B f gamma) (fullHbb S B f gamma)

def fullDirection : Fin 44⊕LocalSlot → FullLocalDomain := Sum.elim uDirection bDirection

def coordinateDirection (z:Fin 44⊕LocalSlot→ℝ) : FullLocalDomain :=
  ((fun i=>z (.inr i)), injectReal internalBasis (fun i=>z (.inl i)))

theorem coordinateDirection_sum (z:Fin 44⊕LocalSlot→ℝ) :
    coordinateDirection z=∑ i,z i • fullDirection i := by
  rw [Fintype.sum_sum_type]
  change ((fun i=>z (.inr i)),injectReal internalBasis (fun i=>z (.inl i))) =
    (∑ i:Fin 44,z (.inl i) • (0,internalBasis i))+
    (∑ i:LocalSlot,z (.inr i) • (boundaryBasis i,0))
  apply Prod.ext
  · change (fun i=>z (.inr i)) = (LinearMap.fst ℝ BoundaryDomain LieDomain)
      ((∑ i:Fin 44,z (.inl i) • (0,internalBasis i))+
        (∑ i:LocalSlot,z (.inr i) • (boundaryBasis i,0)))
    rw [map_add,map_sum,map_sum]
    simp only [map_smul,LinearMap.fst_apply,smul_zero,sum_const_zero,zero_add]
    rw [←boundaryBasis.equivFun_symm_apply]
    simp [boundaryBasis]
  · change injectReal internalBasis (fun i=>z (.inl i)) = (LinearMap.snd ℝ BoundaryDomain LieDomain)
      ((∑ i:Fin 44,z (.inl i) • (0,internalBasis i))+
        (∑ i:LocalSlot,z (.inr i) • (boundaryBasis i,0)))
    rw [map_add,map_sum,map_sum]
    simp only [map_smul,LinearMap.snd_apply,smul_zero,sum_const_zero,add_zero]
    exact internalBasis.equivFun_symm_apply _

theorem fullBlock_entry (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ)
    (i j:Fin 44⊕LocalSlot) :
    fullBlock S B f gamma i j=fullH S B f gamma (fullDirection j) (fullDirection i) := by
  cases i <;> cases j <;> rfl

theorem actual_fullBlock_symm (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ)
    (one:∀e,S.D.twoSpin e=1) :
    ∀ i j,fullBlock S B f gamma i j=fullBlock S B f gamma j i := by
  intro i j
  rw [fullBlock_entry,fullBlock_entry]
  exact (physicalLocalAction_smooth S B f gamma one).isSymmSndFDerivAt (by simp) _ _

theorem fullBlock_eval (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ)
    (z:Fin 44⊕LocalSlot→ℝ) (i:Fin 44⊕LocalSlot) :
    (fullBlock S B f gamma*ᵥrealVec z) i=fullH S B f gamma (coordinateDirection z) (fullDirection i) := by
  rw [coordinateDirection_sum]
  change (∑ j,fullBlock S B f gamma i j*realVec z j) =
    (fullH S B f gamma).flip (fullDirection i) (∑ j,z j • fullDirection j)
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,fullBlock_entry]
  simp [realVec,Complex.real_smul,mul_comm]

theorem fullBlock_realLoss (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ)
    (z:Fin 44⊕LocalSlot→ℝ) :
    realLoss (fullBlock S B f gamma) z=-(fullH S B f gamma (coordinateDirection z) (coordinateDirection z)).re := by
  nth_rw 2 [coordinateDirection_sum]
  rw [map_sum,Complex.re_sum]
  simp only [map_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold realLoss
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←fullBlock_eval]
  simp only [Matrix.mulVec,dotProduct,Complex.re_sum,realVec,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem fullBlock_internal_mixed (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ)
    (z:Fin 44⊕LocalSlot→ℝ)
    (hz:∀i:Fin 44,(fullBlock S B f gamma*ᵥrealVec z) (.inl i)=0) :
    ∀ p:LieDomain,fullH S B f gamma (coordinateDirection z) (0,p)=0 := by
  let L : LieDomain→ₗ[ℝ] ℂ :=
    (fullH S B f gamma (coordinateDirection z)).toLinearMap.comp (LinearMap.inr ℝ BoundaryDomain LieDomain)
  have hL:L=0:=by
    apply internalBasis.ext
    intro i
    exact (fullBlock_eval S B f gamma z (.inl i)).symm.trans (hz i)
  intro p
  exact LinearMap.congr_fun hL p

#print axioms actual_fullBlock_symm
#print axioms fullBlock_realLoss
#print axioms fullBlock_internal_mixed
end
end LQG.Continuum.EPRLNativeFullChart
