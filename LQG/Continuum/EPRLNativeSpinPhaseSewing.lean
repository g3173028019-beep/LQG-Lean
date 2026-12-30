import LQG.Continuum.EPRLNativeGeometricSewnRows

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeWedgeDerivative
open Matrix Finset Complex
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev PhaseKey := Fin 60×Fin 4

/-- The incoming or outgoing tetra face of an actual oriented hinge
wedge; the orientation is the original signed boost orientation. -/
def phaseTet (f:Fin 24) (i:Fin 10) (incoming:Bool):TetInc:=
  let r:=triType (triInc f i)
  let p:=extraPairI r.1 r.2 (translatedFlag f i)
  tetInc f (Fin.ofNat 5 (if incoming then p.2 else p.1))

def phaseFaceIdx (f:Fin 24) (i:Fin 10) (incoming:Bool):Fin 4:=
  Fin.ofNat 4 ((List.finRange 4).findIdx (fun k=>tetraFaceLocal (phaseTet f i incoming) k==i))

def phaseKey (f:Fin 24) (i:Fin 10) (incoming:Bool):PhaseKey :=
  (tetSlot (phaseTet f i incoming),phaseFaceIdx f i incoming)

def phaseKeys (r:Fin 40) (incoming:Bool):List PhaseKey :=
  (List.finRange 24).flatMap fun f=>(List.finRange 10).filterMap fun i=>
    if triType (triInc f i)=realRow r then some (phaseKey f i incoming) else none

theorem actual_phase_face_incidence : ∀ f:Fin 24,∀ i:Fin 10,∀ side:Bool,
    tetraFaceTri (phaseTet f i side) (phaseFaceIdx f i side)=triInc f i := by decide +kernel

/-- Every physical tetrahedron-face phase of a native unpinned hinge
has exactly the two opposite occurrences. This verifies the actual
physical 24-flags and all translated incidences. -/
theorem actual_phase_opposite_permutation :
    ∀ r:Fin 40,(phaseKeys r true).Perm (phaseKeys r false) := by decide +kernel

private theorem map_flatMap_sum {A B:Type*}(φ:B→ℂ)(xs:List A)(G:A→List B):
    ((xs.flatMap G).map φ).sum=(xs.map fun a=>((G a).map φ).sum).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=> simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem map_filterMap_sum {A B:Type*}(φ:B→ℂ)(xs:List A)(G:A→Option B):
    ((xs.filterMap G).map φ).sum=(xs.map fun a=>match G a with | none=>0 | some b=>φ b).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=> cases h:G a <;> simp [List.filterMap_cons,h,ih]

private theorem finRange_sum {n:Nat}(φ:Fin n→ℂ):
    ((List.finRange n).map φ).sum=∑ i,φ i:=by rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem actual_phase_keys_sum (r:Fin 40)(side:Bool)(φ:PhaseKey→ℂ):
    ((phaseKeys r side).map φ).sum=
       ∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then φ (phaseKey f i side) else 0:=by
  unfold phaseKeys
  rw [map_flatMap_sum,finRange_sum]
  apply sum_congr rfl
  intro f _
  rw [map_filterMap_sum,finRange_sum]
  apply sum_congr rfl
  intro i _
  by_cases h:globalSlot f (.inl i)=.inr (.inl r)
  · rw [if_pos h,if_pos ((actual_row_slot r f i).mp h)]
  · rw [if_neg h,if_neg (fun hh=>h ((actual_row_slot r f i).mpr hh))]

/-- An arbitrary common intrinsic tetrahedron-face phase register
cancels from the actual full oriented hinge spin gradient. The
normalization to the hinge basepoint is part of the shared phase
register. -/
theorem actual_phase_cancellation (r:Fin 40)(φ:PhaseKey→ℂ):
    (∑ f:Fin 24,∑ i:Fin 10,if globalSlot f (.inl i)=.inr (.inl r) then
      φ (phaseKey f i true)-φ (phaseKey f i false) else 0)=0:=by
  have h:((phaseKeys r true).map φ).sum=((phaseKeys r false).map φ).sum:=
    ((actual_phase_opposite_permutation r).map φ).sum_eq
  rw [actual_phase_keys_sum,actual_phase_keys_sum] at h
  have e(f:Fin 24)(i:Fin 10):
      (if globalSlot f (.inl i)=.inr (.inl r) then φ (phaseKey f i true)-φ (phaseKey f i false) else 0)=
      (if globalSlot f (.inl i)=.inr (.inl r) then φ (phaseKey f i true) else 0)-
        (if globalSlot f (.inl i)=.inr (.inl r) then φ (phaseKey f i false) else 0):=by split_ifs <;> simp
  simp_rw [e,Finset.sum_sub_distrib,h,sub_self]

#print axioms actual_phase_face_incidence
#print axioms actual_phase_opposite_permutation
#print axioms actual_phase_cancellation
end
end LQG.Continuum.EPRLNativeSewnIncidence
