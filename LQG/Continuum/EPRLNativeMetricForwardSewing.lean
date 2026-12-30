import LQG.Continuum.EPRLNativeGeometricSewing

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeAreaJacobian
open EPRLNativeWedgeDerivative EPRLBulkGeometricPencil
open EPRLNativeHingeDerivative EPRLNativeIntrinsicRodReadout
open EPRLNativeFluxGramReadout
open Matrix Finset Complex
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def triangleTermList (f:Fin 24) (i:Fin 10):List Term :=
  (List.finRange 10).map fun j=>⟨rodMask (rodInc f j)-1,rodCharOffset f i j,areaMatrixI (localOrder f) i j⟩

def triangleTemplate (r:Nat×Nat):List Term :=
  let a:=r.1;let b:=r.2;let c:=a+b
  [⟨a-1,pzero,EPRLBulkGeometricPencil.sq b+EPRLBulkGeometricPencil.sq c-EPRLBulkGeometricPencil.sq a⟩,⟨b-1,maskPoint a,EPRLBulkGeometricPencil.sq a+EPRLBulkGeometricPencil.sq c-EPRLBulkGeometricPencil.sq b⟩,⟨c-1,pzero,EPRLBulkGeometricPencil.sq a+EPRLBulkGeometricPencil.sq b-EPRLBulkGeometricPencil.sq c⟩]

theorem actual_triangle_term_template :
    ∀ f:Fin 24,∀ i:Fin 10,normalized (triangleTermList f i)=normalized (triangleTemplate (triType (triInc f i))) := by decide +kernel

theorem actual_triangle_squares : ∀ f:Fin 24,∀ i:Fin 10,
    let (a,b,c):=tr[i.val]!
    let r:=triType (triInc f i)
    nativeSquaredI (localOrder f) a b=EPRLBulkGeometricPencil.sq r.1 ∧
    nativeSquaredI (localOrder f) a c=EPRLBulkGeometricPencil.sq (r.1+r.2) ∧
    nativeSquaredI (localOrder f) b c=EPRLBulkGeometricPencil.sq r.2 := by decide +kernel

def triangleDenom (r:Nat×Nat):ℝ:=1296*Real.sqrt (heronRad ((EPRLBulkGeometricPencil.sq r.1:ℝ)/324)
    ((EPRLBulkGeometricPencil.sq (r.1+r.2):ℝ)/324) ((EPRLBulkGeometricPencil.sq r.2:ℝ)/324))

theorem actual_triangle_denom (f:Fin 24)(i:Fin 10):
    localDenom f i=triangleDenom (triType (triInc f i)):=by
  have h:=actual_triangle_squares f i
  unfold localDenom triangleDenom
  rcases he:tr[i.val]! with ⟨a,b,c⟩
  simp only [he] at h ⊢
  unfold nativeSquaredR
  rw [h.1,h.2.1,h.2.2]
  norm_num

def intrinsicTriangleValue (q:Torus) (y:RodType→ℂ) (ty:Nat×Nat):ℂ:=
  termsEval (q 0) (q 1) (q 2) (q 3) (fun j=>y (Fin.ofNat 15 j)) (triangleTemplate ty)/
    (triangleDenom ty:ℂ)

/-- Normalized actual local Heron row depends on the true translated
triangle type, not on a choice of local vertex representative. -/
theorem actual_normalized_triangle (q:Torus) (y:RodType→ℂ) (f:Fin 24) (i:Fin 10):
    localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) f (.inl i)/
      basePhase q (triBase (triInc f i)) = intrinsicTriangleValue q y (triType (triInc f i)) := by
  change localHeron f (fun j=>localRodArray q y (rodInc f j)) i / _ = _
  unfold localHeron intrinsicTriangleValue
  rw [actual_triangle_denom]
  have e:termsEval (q 0) (q 1) (q 2) (q 3) (fun j=>y (Fin.ofNat 15 j)) (triangleTermList f i)=
      termsEval (q 0) (q 1) (q 2) (q 3) (fun j=>y (Fin.ofNat 15 j)) (triangleTemplate (triType (triInc f i))) := by
    rw [←normalized_preserves_eval,actual_triangle_term_template,normalized_preserves_eval]
  rw [←e,terms_eval_is_sum]
  unfold triangleTermList
  rw [List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [div_right_comm]
  congr 1
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  change (areaMatrixR (localOrder f) i j:ℂ)*localRodArray q y (rodInc f j)/basePhase q (triBase (triInc f i))=_
  rw [areaMatrixR,Matrix.map_apply]
  change (((areaMatrixI (localOrder f) i j:ℝ):ℂ) *
      (basePhase q (rodBase (rodInc f j))*y (Fin.ofNat 15 (rodMask (rodInc f j)-1)))) /
        basePhase q (triBase (triInc f i))=_
  unfold termEval
  have hh:=actual_rod_charOffset q f i j
  unfold pointCharacter at hh
  change (areaMatrixI (localOrder f) i j:ℂ) *
    (basePhase q (rodBase (rodInc f j))*y (Fin.ofNat 15 (rodMask (rodInc f j)-1))) /
      basePhase q (triBase (triInc f i)) = _
  calc
    _=(areaMatrixI (localOrder f) i j:ℂ)*
      (basePhase q (rodBase (rodInc f j))/basePhase q (triBase (triInc f i)))*
      y (Fin.ofNat 15 (rodMask (rodInc f j)-1)) := by ring
    _=_:=by rw [←hh]; simp [Function.comp_apply]; push_cast; ring; simp

def intrinsicTetValue (q:Torus) (y:RodType→ℂ) (ty:Nat×Nat×Nat) (k:Fin 5):ℂ:=
  complexReadout (tetBaseSquared ty)
    (fun j=>basePhase q (tetRodOffset ty j)*y (Fin.ofNat 15 (tetRodMask ty j-1))) (.inr k)

theorem actual_tet_rod_disjoint : ∀ t:TetInc,∀ k:Fin 6,
    tetBase t<16 ∧ tetRodOffset (tetType t) k<16 ∧ tetBase t&&&tetRodOffset (tetType t) k=0:=by decide +kernel

theorem actual_local_tet_indices : ∀ f:Fin 24,∀ a:Fin 5,
    localTetFlag (tetInc f a)=f ∧ localTetIdx (tetInc f a)=a:=by decide +kernel

/-- The actual five shared shape coordinates also depend only on
one physical tetra type, using the exact six local rods. -/
theorem actual_normalized_shape (q:Torus) (y:RodType→ℂ) (f:Fin 24) (a k:Fin 5):
    localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) f (.inr (a,k))/
      basePhase q (tetBase (tetInc f a))=intrinsicTetValue q y (tetType (tetInc f a)) k := by
  let t:=tetInc f a
  have h:=actual_concrete_tetra_readout q (localRodArray q y) t (.inr k)
  have hv:(fun j=>localRodArray q y (tetRodInc t j)/basePhase q (tetBase t))=
      fun j=>basePhase q (tetRodOffset (tetType t) j)*y (Fin.ofNat 15 (tetRodMask (tetType t) j-1)) := by
    funext j
    obtain ⟨_,hm,hb⟩:=actual_tetra_rod_incidence t j
    obtain ⟨h1,h2,h3⟩:=actual_tet_rod_disjoint t j
    unfold localRodArray
    rw [hm,hb,actual_basePhase_add q _ _ h1 h2 h3]
    field_simp [basePhase_ne_zero q _]
  rw [hv] at h
  change intrinsicTetValue q y (tetType t) k=
    localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) (localTetFlag t)
      (.inr (localTetIdx t,k))/basePhase q (tetBase t) at h
  rw [(actual_local_tet_indices f a).1,(actual_local_tet_indices f a).2] at h
  exact h.symm

theorem actual_tri_slot_type (t u:TriInc) (h:triSlot t=triSlot u):triType t=triType u := by
  have ht:triIndex t<50:=by
    have H:∀ i:TriInc,triIndex i<50:=by decide +kernel
    exact H t
  have hu:triIndex u<50:=by
    have H:∀ i:TriInc,triIndex i<50:=by decide +kernel
    exact H u
  unfold triSlot at h
  have he:triIndex t=triIndex u:=by
    split at h <;> split at h
    · exact congrArg (fun i:Fin 10=>i.val) (Sum.inl.inj h)
    · contradiction
    · contradiction
    · have he:=congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h))
      change (triIndex t-10)%40=(triIndex u-10)%40 at he
      omega
  exact (List.idxOf_inj (native_shared_type_census.2.2.2.2.1 t)).mp he

theorem actual_tet_slot_type (t u:TetInc) (h:tetSlot t=tetSlot u):tetType t=tetType u := by
  have ht:tetTypes.idxOf (tetType t)<60:=by
    have H:∀ i:TetInc,tetTypes.idxOf (tetType i)<60:=by decide +kernel
    exact H t
  have hu:tetTypes.idxOf (tetType u)<60:=by
    have H:∀ i:TetInc,tetTypes.idxOf (tetType i)<60:=by decide +kernel
    exact H u
  have he:=congrArg Fin.val h
  change tetTypes.idxOf (tetType t)%60=tetTypes.idxOf (tetType u)%60 at he
  rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] at he
  exact (List.idxOf_inj (native_shared_type_census.2.2.2.2.2 t)).mp he

theorem actual_local_chart_shared (q:Torus) (y:RodType→ℂ) (f g:Fin 24) (i j:LocalSlot)
    (h:globalSlot f i=globalSlot g j):
    localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) f i/basePhase q (localBase f i)=
    localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) g j/basePhase q (localBase g j):=by
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      change triSlot (triInc f i)=triSlot (triInc g j) at h
      change _/basePhase q (triBase (triInc f i))=_/basePhase q (triBase (triInc g j))
      rw [actual_normalized_triangle,actual_normalized_triangle,actual_tri_slot_type _ _ h]
    | inr j=>
      rcases j with ⟨a,k⟩
      change triSlot (triInc f i)=.inr (.inr (tetSlot (tetInc g a),k)) at h
      unfold triSlot at h
      split at h <;> simp at h
  | inr i=>
    cases j with
    | inl j=>
      rcases i with ⟨a,k⟩
      change .inr (.inr (tetSlot (tetInc f a),k))=triSlot (triInc g j) at h
      unfold triSlot at h
      split at h <;> simp at h
    | inr j=>
      rcases i with ⟨a,k⟩;rcases j with ⟨b,l⟩
      have hh:tetSlot (tetInc f a)=tetSlot (tetInc g b) ∧ k=l:=by
        simpa [globalSlot] using h
      change _/basePhase q (tetBase (tetInc f a))=_/basePhase q (tetBase (tetInc g b))
      rw [actual_normalized_shape,actual_normalized_shape,actual_tet_slot_type _ _ hh.1,hh.2]

/-- The independently defined true global metric readout has exactly
the intended 35 physical local components under the actual pullback.
No forward seam compatibility premise remains. -/
theorem actual_metric_forward_pullback (q:Torus) (y:RodType→ℂ) (f:Fin 24):
    pullback q f*ᵥactualGlobalMetric q (nativeLocalMetric concreteNativeShape) y=
      localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) f := by
  funext i
  rw [pullback_apply]
  let s:= globalSlot f i
  let g:Fin 24:=(slotRep s).1
  let j:LocalSlot:=(slotRep s).2
  have hs:globalSlot g j=globalSlot f i:=actual_slot_representative s
  have h:=actual_local_chart_shared q y g f j i hs
  change basePhase q (localBase f i)*
    (localReadoutArray (nativeLocalMetric concreteNativeShape) (localRodArray q y) g j/basePhase q (localBase g j))=_
  rw [h]
  field_simp [basePhase_ne_zero q _]

theorem actual_optical_forward_pullback (q:Torus) (x:Rods) (f:Fin 24):
    pullback q f*ᵥnativePhysicalMetric q 0 x=
      nativeLocalMetric concreteNativeShape f
       (fun j=>localRodArray q (assembleRods 0 x) (rodInc f j)) :=
  actual_metric_forward_pullback q (assembleRods 0 x) f

#print axioms actual_normalized_triangle
#print axioms actual_normalized_shape
#print axioms actual_metric_forward_pullback
end
end LQG.Continuum.EPRLNativeSewnIncidence
