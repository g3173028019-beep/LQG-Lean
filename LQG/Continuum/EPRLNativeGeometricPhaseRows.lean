import LQG.Continuum.EPRLNativeSpinPhaseSewing

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLFixedAreaComplement
open EPRLNativeWedgeDerivative EPRLBulkGeometricPencil
open EPRLFixedAreaComplement.MicroscopicStencil
open Matrix Finset Complex
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The literal physical spin-gradient row when each original wedge
has its signed boost derivative and its incident normalized coherent
phase difference. The latter is not assumed zero in a single wedge;
the actual geometric incoming/outgoing incidence cancels it. -/
theorem actual_sewn_spin_with_phase (gamma:ℝ)(q:Torus)(x:Rods)(Q:Fin 24→LocalQ)
    (hLocal:∀ f,pullback q f*ᵥnativePhysicalMetric q 0 x=
       nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f))
    (r:Fin 40) (φ:PhaseKey→ℂ)
    (hSpin:∀ f i,globalSlot f (.inl i)=.inr (.inl r)→
      (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
        basePhase q (triBase (triInc f i))=
        (Complex.I*(gamma:ℂ))*(2*(hingeArea r:ℂ)*(729/4096))*
        (∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j/basePhase q (triBase (triInc f i)))+
        (φ (phaseKey f i true)-φ (phaseKey f i false))) :
    (EPRLNativeFixedAreaInverse.restrict (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x)) (.inl r)=
      ((Complex.I*(gamma:ℂ))•actualSource q x) (.inl r):=by
  unfold EPRLNativeFixedAreaInverse.restrict
  rw [actual_sewn_row]
  simp_rw [hLocal,Fintype.sum_sum_type]
  let C:ℂ:=(Complex.I*(gamma:ℂ))*(2*(hingeArea r:ℂ)*(729/4096))
  have hE(f:Fin 24)(i:Fin 10):
      (if globalSlot f (.inl i)=.inr (.inl r) then
        (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
          basePhase q (localBase f (.inl i)) else 0)=
      C*(if globalSlot f (.inl i)=.inr (.inl r) then
          ∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j/basePhase q (triBase (triInc f i)) else 0)+
      (if globalSlot f (.inl i)=.inr (.inl r) then φ (phaseKey f i true)-φ (phaseKey f i false) else 0):=by
    by_cases hi:globalSlot f (.inl i)=.inr (.inl r)
    · simp only [hi,if_true]
      exact hSpin f i hi
    · simp [hi]
  simp only [globalSlot,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,sum_const_zero,add_zero]
  change (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
        (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
          basePhase q (localBase f (.inl i)) else 0)=_
  simp_rw [hE,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [actual_phase_cancellation,add_zero,actual_optical_geometric_rows]
  change C*_= (Complex.I*(gamma:ℂ))*actualAreaDeficit q x r
  unfold C actualAreaDeficit
  ring

def tetOccurrences (t:Fin 60):List TetInc :=
  (List.finRange 120).filter fun i=>tetSlot i==t

theorem true_tet_two_sides : ∀ t:Fin 60,(tetOccurrences t).length=2 := by decide +kernel

def tetSideA (t:Fin 60):TetInc:=(tetOccurrences t)[0]!
def tetSideB (t:Fin 60):TetInc:=(tetOccurrences t)[1]!

theorem true_tet_sides : ∀ t:Fin 60,tetSideA t≠tetSideB t ∧
    tetSlot (tetSideA t)=t ∧ tetSlot (tetSideB t)=t ∧
    (∀ i:TetInc,tetSlot i=t→i=tetSideA t∨i=tetSideB t):=by decide +kernel

def localShapeRow (q:Torus) (x:Rods) (Q:Fin 24→LocalQ) (t:TetInc) (k:Fin 5):ℂ:=
  (Q (localTetFlag t)*ᵥnativeLocalMetric concreteNativeShape (localTetFlag t)
    (opticalLocalRods q x (localTetFlag t))) (.inr (localTetIdx t,k))/basePhase q (tetBase t)

theorem local_shape_tet_transport (q:Torus)(x:Rods)(Q:Fin 24→LocalQ)
    (f:Fin 24)(a k:Fin 5):
    localShapeRow q x Q (tetInc f a) k=
      (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inr (a,k))/
        basePhase q (localBase f (.inr (a,k))) := by
  have h:∀ f:Fin 24,∀ a:Fin 5,localTetFlag (tetInc f a)=f ∧ localTetIdx (tetInc f a)=a:=by decide +kernel
  unfold localShapeRow
  rw [(h f a).1,(h f a).2]
  rfl

/-- Each of the actual sixty physical tetrahedron shape rows has
exactly two original sides, whose normalized mixed derivatives
cancel when the common metric-boundary chart has been proved. -/
theorem actual_sewn_shape_pair (q:Torus)(x:Rods)(Q:Fin 24→LocalQ)
    (hLocal:∀ f,pullback q f*ᵥnativePhysicalMetric q 0 x=
       nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f))
    (t:Fin 60)(k:Fin 5)
    (hPair:localShapeRow q x Q (tetSideA t) k+localShapeRow q x Q (tetSideB t) k=0):
    (EPRLNativeFixedAreaInverse.restrict (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x)) (.inr (t,k))=0:=by
  unfold EPRLNativeFixedAreaInverse.restrict
  rw [actual_sewn_row]
  simp_rw [hLocal,Fintype.sum_sum_type]
  have noSpin(f:Fin 24)(i:Fin 10):globalSlot f (.inl i)≠.inr (.inr (t,k)):=by
    change triSlot (triInc f i)≠_
    unfold triSlot
    split <;> simp
  simp_rw [if_neg (noSpin _ _)]
  simp only [sum_const_zero,zero_add,Fintype.sum_prod_type]
  have e(f:Fin 24)(a j:Fin 5):
      (if globalSlot f (.inr (a,j))=.inr (.inr (t,k)) then
        (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inr (a,j))/
          basePhase q (localBase f (.inr (a,j))) else 0)=
        if tetSlot (tetInc f a)=t ∧ j=k then localShapeRow q x Q (tetInc f a) k else 0:=by
    simp only [globalSlot,Sum.inr.injEq,Prod.mk.injEq]
    split_ifs with h
    · rw [h.2,local_shape_tet_transport]
    · rfl
  simp_rw [e]
  have hsum(f:Fin 24)(a:Fin 5):
      (∑ j:Fin 5,if tetSlot (tetInc f a)=t ∧ j=k then localShapeRow q x Q (tetInc f a) k else 0)=
      if tetSlot (tetInc f a)=t then localShapeRow q x Q (tetInc f a) k else 0:=by
    by_cases ht:tetSlot (tetInc f a)=t <;> simp [ht]
  simp_rw [hsum]
  let E:Fin 24×Fin 5≃TetInc:=
    {toFun:=fun a=>tetInc a.1 a.2
     invFun:=fun i=>(localTetFlag i,localTetIdx i)
     left_inv:=by
       have h:∀ f:Fin 24,∀ a:Fin 5,localTetFlag (tetInc f a)=f ∧ localTetIdx (tetInc f a)=a:=by decide +kernel
       rintro ⟨f,a⟩
       exact Prod.ext (h f a).1 (h f a).2
     right_inv:=local_tet_split}
  have hp:(∑ p:Fin 24×Fin 5,if tetSlot (tetInc p.1 p.2)=t then localShapeRow q x Q (tetInc p.1 p.2) k else 0)=
      ∑ f:Fin 24,∑ a:Fin 5,if tetSlot (tetInc f a)=t then localShapeRow q x Q (tetInc f a) k else 0:=
    Fintype.sum_prod_type _
  rw [←hp]
  have hh: (∑ p:Fin 24×Fin 5,if tetSlot (tetInc p.1 p.2)=t then localShapeRow q x Q (tetInc p.1 p.2) k else 0)=
      ∑ i:TetInc,if tetSlot i=t then localShapeRow q x Q i k else 0:=
    Fintype.sum_equiv E _ _ (fun _=>rfl)
  rw [hh]
  have hs:∀ i:TetInc,tetSlot i=t↔i=tetSideA t∨i=tetSideB t:=by
    intro i
    constructor
    · exact (true_tet_sides t).2.2.2 i
    · rintro (rfl|rfl)
      · exact (true_tet_sides t).2.1
      · exact (true_tet_sides t).2.2.1
  have he(i:TetInc):
      (if tetSlot i=t then localShapeRow q x Q i k else 0)=
      (if i=tetSideA t then localShapeRow q x Q i k else 0)+(if i=tetSideB t then localShapeRow q x Q i k else 0):=by
    by_cases h:i=tetSideA t
    · subst i
      simp [(true_tet_sides t).2.1,(true_tet_sides t).1]
    · by_cases h':i=tetSideB t
      · subst i
        simp [(true_tet_sides t).2.2.1,h]
      · simp [h,h',show tetSlot i≠t from fun z=>((hs i).mp z).elim h h']
  simp_rw [he,Finset.sum_add_distrib]
  simpa using hPair

#print axioms actual_sewn_spin_with_phase
#print axioms true_tet_sides
#print axioms actual_sewn_shape_pair
end
end LQG.Continuum.EPRLNativeSewnIncidence
