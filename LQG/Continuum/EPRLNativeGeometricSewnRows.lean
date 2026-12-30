import LQG.Continuum.EPRLNativeGeometricSewing

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLFixedAreaComplement
open EPRLNativeWedgeDerivative EPRLBulkGeometricPencil
open EPRLFixedAreaComplement.MicroscopicStencil EPRLNativeHingeDerivative
open Matrix Finset Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def opticalLocalRods (q:Torus) (x:Rods) (f:Fin 24):Selected :=
  fun j=>localRodArray q (assembleRods 0 x) (rodInc f j)

theorem actual_optical_rod_value (q:Torus) (x:Rods) (f:Fin 24) (j:Fin 10):
    opticalLocalRods q x f j=basePhase q (rodBase (rodInc f j))*
      Sum.elim (0:Selected) x (rodSplit (Fin.ofNat 15 (rodMask (rodInc f j)-1))) := rfl

private theorem eval_flatMap {A B:Type*}(F:B→ℂ)(xs:List A)(G:A→List B):
    ((xs.flatMap G).map F).sum=(xs.map fun a=>((G a).map F).sum).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=> simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem eval_filterMap {A B:Type*}(F:B→ℂ)(xs:List A)(G:A→Option B):
    ((xs.filterMap G).map F).sum=(xs.map fun a=>match G a with | none=>0 | some b=>F b).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    cases h:G a <;> simp [List.filterMap_cons,h,ih]

private theorem eval_finRange {n:Nat}(F:Fin n→ℂ):
    ((List.finRange n).map F).sum=∑ i:Fin n,F i:=by
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem actual_row_slot (r:Fin 40) (f:Fin 24) (i:Fin 10):
    globalSlot f (.inl i)=.inr (.inl r) ↔ triType (triInc f i)=realRow r := by
  have h:∀ r:Fin 40,∀ f:Fin 24,∀ i:Fin 10,
    globalSlot f (.inl i)=.inr (.inl r) ↔ triType (triInc f i)=realRow r:=by decide +kernel
  exact h r f i

theorem actual_optical_rodVal (x:Rods) (k:Fin 5):
    rodVal (x 0) (x 1) (x 2) (x 3) (x 4) k.val=x k := by fin_cases k <;> rfl

/-- Each actual per-face local real wedge coefficient is sewn with
the genuine relative Bloch phase. The finite translated incidence
sums to the already exact native Laurent D. -/
theorem actual_optical_geometric_rows (q:Torus) (x:Rods) (r:Fin 40):
    (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
      ∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j/basePhase q (triBase (triInc f i))
      else 0)=
      D (q 0) (q 1) (q 2) (q 3) (x 0) (x 1) (x 2) (x 3) (x 4) (realRow r) := by
  rw [←actual_sewn_stencil_eval q x r,terms_eval_is_sum]
  unfold geometricTermList
  rw [eval_flatMap,eval_finRange]
  apply sum_congr rfl
  intro f _
  rw [eval_flatMap,eval_finRange]
  apply sum_congr rfl
  intro i _
  by_cases hi:globalSlot f (.inl i)=.inr (.inl r)
  · have hj:triType (triInc f i)=realRow r:=(actual_row_slot r f i).mp hi
    rw [if_pos hi,if_pos hj,eval_filterMap,eval_finRange]
    apply sum_congr rfl
    intro j _
    rw [actual_optical_rod_value]
    cases h:rodSplit (Fin.ofNat 15 (rodMask (rodInc f j)-1)) with
    | inl k=>simp
    | inr k=>
      change (localWedgeCoeff f i j:ℂ)*(basePhase q (rodBase (rodInc f j))*x k)/
        basePhase q (triBase (triInc f i)) =
        termEval (q 0) (q 1) (q 2) (q 3) (rodVal (x 0) (x 1) (x 2) (x 3) (x 4))
          (localGeometricTerm f i j k)
      unfold termEval localGeometricTerm
      rw [actual_optical_rodVal]
      have hh:=actual_rod_charOffset q f i j
      unfold pointCharacter at hh
      calc
        _=(localWedgeCoeff f i j:ℂ)*(basePhase q (rodBase (rodInc f j))/basePhase q (triBase (triInc f i)))*x k:=by ring
        _=_:=by rw [←hh];ring
  · have hj:triType (triInc f i)≠realRow r:=fun h=>hi ((actual_row_slot r f i).mpr h)
    rw [if_neg hi,if_neg hj]
    rfl

lemma conjugate_basePhase (q:Torus) (b:Nat):conj (basePhase q b)=(basePhase q b)⁻¹:=by
  unfold basePhase
  rw [map_prod,←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · rw [←Circle.coe_inv_eq_conj,Circle.coe_inv]
  · simp

/-- Actual adjoint pullback row formula; the physical phase in the
outgoing row is the inverse of its incoming row phase. -/
theorem actual_sewn_row (q:Torus) (Q:Fin 24→LocalQ) (z:FullVector) (s:FullSlots):
    (sewnHessian q Q*ᵥz) s=
    ∑ f:Fin 24,∑ i:LocalSlot,if globalSlot f i=s then
      (Q f*ᵥ(pullback q f*ᵥz)) i/basePhase q (localBase f i) else 0:=by
  unfold sewnHessian
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro f _
  rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_apply,pullback]
  split_ifs
  · rw [Complex.star_def,conjugate_basePhase,div_eq_mul_inv,mul_comm]
  · simp

theorem hingeGram_area_join (r:Fin 40):
    Real.sqrt ((hingeGramI (realRow r).1 (realRow r).2:ℝ)/324^2)=2*hingeArea r := by
  have hI: ∀ r:Fin 40,heronInteger (realRow r)=4*hingeGramI (realRow r).1 (realRow r).2:=by decide +kernel
  have hP:∀ r:Fin 40,0<hingeGramI (realRow r).1 (realRow r).2:=by decide +kernel
  have hp:0<(hingeGramI (realRow r).1 (realRow r).2:ℝ):=by exact_mod_cast hP r
  unfold hingeArea
  rw [hI r]
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Real.sqrt_div hp.le]
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(2:ℝ)),
    Real.sqrt_sq (by norm_num:0≤(324:ℝ))]
  ring

/-- The original physical local spin derivatives, in their literal
signed native wedge indexing, assemble to the actual global optical
spin-gradient row. The local analytic Hessian identification and
forward metric-chart pullback are the only remaining inputs here. -/
theorem actual_sewn_spin_geometric_row (gamma:ℝ)(q:Torus)(x:Rods)(Q:Fin 24→LocalQ)
    (hLocal:∀ f,pullback q f*ᵥnativePhysicalMetric q 0 x=
       nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f))
    (hSpin:∀ r:Fin 40,∀ f i,globalSlot f (.inl i)=.inr (.inl r)→
      (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)=
        (Complex.I*(gamma:ℂ))*(2*(hingeArea r:ℂ)*(729/4096))*
        (∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j))
    (r:Fin 40):
    (EPRLNativeFixedAreaInverse.restrict (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x)) (.inl r)=
      ((Complex.I*(gamma:ℂ))•actualSource q x) (.inl r):=by
  unfold EPRLNativeFixedAreaInverse.restrict
  rw [actual_sewn_row]
  simp_rw [hLocal,Fintype.sum_sum_type]
  -- use the exact outgoing row weight and factor out the common physical area
  have hE : (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
        (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
          basePhase q (localBase f (.inl i)) else 0) =
      ((Complex.I*(gamma:ℂ))*(2*(hingeArea r:ℂ)*(729/4096)))*
        (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
          ∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j/basePhase q (triBase (triInc f i))
          else 0):=by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro i _
    by_cases hi:globalSlot f (.inl i)=.inr (.inl r)
    · rw [if_pos hi,if_pos hi,hSpin _ _ _ hi]
      change _/basePhase q (triBase (triInc f i))=_
      rw [←Finset.sum_div]
      ring
    · rw [if_neg hi,if_neg hi,mul_zero]
  simp only [globalSlot,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,sum_const_zero,add_zero]
  -- preserve the actual globalSlot in the triangle rows
  change (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
        (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
          basePhase q (localBase f (.inl i)) else 0)=_
  rw [hE,actual_optical_geometric_rows]
  change _=(Complex.I*(gamma:ℂ))*actualAreaDeficit q x r
  unfold actualAreaDeficit
  ring

#print axioms actual_optical_geometric_rows
#print axioms actual_sewn_row
#print axioms hingeGram_area_join
#print axioms actual_sewn_spin_geometric_row
end
end LQG.Continuum.EPRLNativeSewnIncidence
