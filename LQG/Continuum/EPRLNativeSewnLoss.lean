import LQG.Continuum.EPRLNativeSewnIncidence
import LQG.Continuum.EPRLNativeFixedAreaRestriction

/-! The actual shared-spin/shape Bloch pullback for one of the 24
native vertex flags. The 350-vector has the ten genuine pinned
triangle coordinates first, the forty actual unpinned triangle
coordinates next, and the sixty physical tetrahedral 5-tuples. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLFixedAreaComplement Matrix
open scoped Matrix BigOperators ComplexConjugate
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev LocalSlot := Fin 10 ⊕ (Fin 5×Fin 5)
abbrev LocalVector := LocalSlot→ℂ
abbrev LocalQ := Matrix LocalSlot LocalSlot ℂ

def tetInc (f:Fin 24) (i:Fin 5) : TetInc := Fin.ofNat 120 (5*f.val+i.val)
def triInc (f:Fin 24) (i:Fin 10) : TriInc := Fin.ofNat 240 (10*f.val+i.val)
def rodInc (f:Fin 24) (i:Fin 10) : RodInc := Fin.ofNat 240 (10*f.val+i.val)

def tetSlot (t:TetInc) : Fin 60 := Fin.ofNat 60 (tetTypes.idxOf (tetType t))
def triIndex (t:TriInc) : Nat := triTypes.idxOf (triType t)
def triSlot (t:TriInc) : FullSlots :=
  if h:triIndex t<10 then .inl ⟨triIndex t,h⟩ else .inr (.inl (Fin.ofNat 40 (triIndex t-10)))

def globalSlot (f:Fin 24) : LocalSlot→FullSlots
  | .inl i=>triSlot (triInc f i)
  | .inr (i,k)=>.inr (.inr (tetSlot (tetInc f i),k))
def localBase (f:Fin 24) : LocalSlot→ℕ
  | .inl i=>triBase (triInc f i)
  | .inr (i,_)=>tetBase (tetInc f i)

def pullback (q:Torus) (f:Fin 24) : Matrix LocalSlot FullSlots ℂ :=
  fun i j=>if globalSlot f i=j then basePhase q (localBase f i) else 0

theorem pullback_apply (q:Torus) (f:Fin 24) (z:FullVector) (i:LocalSlot) :
    (pullback q f *ᵥ z) i=basePhase q (localBase f i)*z (globalSlot f i) := by
  simp [pullback,Matrix.mulVec,dotProduct,ite_mul]

def normalizedRod (q:Torus) (x:RodInc→ℂ) (i:RodInc) : ℂ :=
  x i/basePhase q (rodBase i)

def localRodArray (q:Torus) (y:RodType→ℂ) (i:RodInc) : ℂ :=
  basePhase q (rodBase i)*y (Fin.ofNat 15 (rodMask i-1))

/-- Actual global sewing uses adjoints of the physical basepoint
readout maps, never an artificial independent spin variable on each
local flag. -/
def sewnHessian (q:Torus) (Q:Fin 24→LocalQ) : FullHessian :=
  ∑ f:Fin 24,(pullback q f)ᴴ * Q f * pullback q f

def localLoss (Q:LocalQ) (z:LocalVector) : ℝ :=
  -((∑ i:LocalSlot,conj (z i)*(Q*ᵥz) i).re)

private theorem pullback_contract {A B:Type*} [Fintype A] [Fintype B]
    (P:Matrix A B ℂ) (Q:Matrix A A ℂ) (z:B→ℂ) :
    (∑ i:B,conj (z i)*((Pᴴ*Q*P)*ᵥz) i)=
      ∑ i:A,conj ((P*ᵥz) i)*(Q*ᵥ(P*ᵥz)) i := by
  rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec z Pᴴ (Q*P),←Matrix.mulVec_mulVec z Q P]
  let w:=Q*ᵥ(P*ᵥz)
  change (∑ i:B,conj (z i)*(Pᴴ*ᵥw) i)=∑ i:A,conj ((P*ᵥz) i)*w i
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,map_sum,map_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Real Hermitian loss of the actual sewn global 350-slot Hessian
is literally the sum of the local Schur losses of its true shared
spin/shape pullbacks. -/
theorem actual_sewn_loss (q:Torus) (Q:Fin 24→LocalQ) (z:FullVector) :
    fullNegativeHermitian (sewnHessian q Q) z=
      ∑ f:Fin 24,localLoss (Q f) (pullback q f*ᵥz) := by
  unfold fullNegativeHermitian sewnHessian localLoss
  rw [show ((∑ f:Fin 24,(pullback q f)ᴴ*Q f*pullback q f)*ᵥz)=
      ∑ f:Fin 24,((pullback q f)ᴴ*Q f*pullback q f)*ᵥz by
    simp [Matrix.sum_mulVec]]
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [pullback_contract,Complex.re_sum,Finset.sum_neg_distrib]

/-- A genuine zero of the global real loss has zero loss in every
one of its 24 physical local Schur pencils. This conclusion is forced
by the actual sewn pullback, not assumed as a separate gluing rule. -/
theorem actual_sewn_loss_zero (q:Torus) (Q:Fin 24→LocalQ) (z:FullVector)
    (nonnegative:∀ f u,0≤localLoss (Q f) u) :
    fullNegativeHermitian (sewnHessian q Q) z=0 ↔
      ∀ f,localLoss (Q f) (pullback q f*ᵥz)=0 := by
  rw [actual_sewn_loss]
  constructor
  · intro h f
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun f _=>nonnegative f _)).mp h f (Finset.mem_univ f)
  · intro h
    simp [h]

#print axioms actual_sewn_loss
#print axioms actual_sewn_loss_zero
end
end LQG.Continuum.EPRLNativeSewnIncidence
