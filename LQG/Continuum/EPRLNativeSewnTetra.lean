import LQG.Continuum.EPRLNativeSewnReconstruct

/-! Actual tetrahedron face readout under translated native Bloch
sewing. The same physical tetra type sees the same four shared
triangle areas and five shared intrinsic shape rows, after translating
its basepoint. This identifies the actual seam values entering the
local geometric six-rod reconstruction. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLBulkGeometricPencil Matrix Finset
open scoped Matrix BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def tetraFaceLocal (t:TetInc) (j:Fin 4) : Fin 10 :=
  let v:=((List.range 5).eraseIdx (t.val%5)).eraseIdx j.val
  Fin.ofNat 10 (tr.idxOf (v[0]!,v[1]!,v[2]!))
def tetraFaceTri (t:TetInc) (j:Fin 4) : TriInc := triInc (localTetFlag t) (tetraFaceLocal t j)
def typeVertices (ty:Nat×Nat×Nat) : List Nat := [0,ty.1,ty.1+ty.2.1,ty.1+ty.2.1+ty.2.2]
def typeFacePair (ty:Nat×Nat×Nat) (j:Fin 4) : Nat×Nat :=
  let v:=(typeVertices ty).eraseIdx j.val
  (v[1]!-v[0]!,v[2]!-v[1]!)
def typeFaceOffset (ty:Nat×Nat×Nat) (j:Fin 4) : Nat := ((typeVertices ty).eraseIdx j.val)[0]!

/-- Every true tetrahedral face is mapped to its genuine physical
triangle translation type and basepoint. -/
theorem actual_tetra_face : ∀ t:TetInc,∀ j:Fin 4,
    triType (tetraFaceTri t j)=typeFacePair (tetType t) j ∧
    triBase (tetraFaceTri t j)=tetBase t+typeFaceOffset (tetType t) j ∧
    tetBase t<16 ∧ typeFaceOffset (tetType t) j<16 ∧
    tetBase t &&& typeFaceOffset (tetType t) j=0 := by decide +kernel

private theorem disjoint_bits : ∀ b∈List.range 16,∀ c∈List.range 16,
    b&&&c=0→∀ i:Fin 4,(b+c).testBit i.val=(b.testBit i.val || c.testBit i.val) ∧
      !(b.testBit i.val && c.testBit i.val)=true := by decide +kernel

theorem actual_basePhase_add (q:Torus) (b c:Nat) (hb:b<16) (hc:c<16) (hd:b&&&c=0) :
    basePhase q (b+c)=basePhase q b*basePhase q c := by
  unfold basePhase
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨h1,h2⟩:=disjoint_bits b (List.mem_range.mpr hb) c (List.mem_range.mpr hc) hd i
  rw [h1]
  cases he:b.testBit i.val <;> cases hf:c.testBit i.val <;> simp [he,hf] at h2 ⊢

/-- Four original area components and five true shape components of
one actual physical tetrahedron, all translated to its basepoint. -/
def tetraLocalReadout (q:Torus) (u:Fin 24→LocalVector) (t:TetInc) : Fin 4⊕Fin 5→ℂ
  | .inl j => u (localTetFlag t) (.inl (tetraFaceLocal t j))/basePhase q (tetBase t)
  | .inr j => u (localTetFlag t) (.inr (localTetIdx t,j))/basePhase q (tetBase t)

def physicalTetReadout (q:Torus) (z:FullVector) (t:TetInc) : Fin 4⊕Fin 5→ℂ
  | .inl j=>basePhase q (typeFaceOffset (tetType t) j)*z (triSlot (tetraFaceTri t j))
  | .inr j=>z (.inr (.inr (tetSlot t,j)))

theorem actual_tetra_readout (q:Torus) (z:FullVector) (t:TetInc) :
    tetraLocalReadout q (fun f=>pullback q f*ᵥz) t=physicalTetReadout q z t := by
  funext j
  cases j with
  | inl j=>
    simp only [tetraLocalReadout,physicalTetReadout,pullback_apply,localBase,globalSlot]
    change basePhase q (triBase (tetraFaceTri t j))*z (triSlot (tetraFaceTri t j))/basePhase q (tetBase t)=_
    obtain ⟨_,hb,h1,h2,h3⟩:=actual_tetra_face t j
    rw [hb,actual_basePhase_add q _ _ h1 h2 h3]
    field_simp [basePhase_ne_zero q _]
  | inr j=>
    simp only [tetraLocalReadout,physicalTetReadout,pullback_apply,localBase,globalSlot,local_tet_split]
    field_simp [basePhase_ne_zero q _]

/-- Since the global readout is genuinely shared, the actual four
face and five shape entries coincide for translated copies of the
same native tetrahedron; this is not a seam-agreement assumption. -/
theorem actual_translated_tetra_readout_equal (q:Torus) (z:FullVector) (t u:TetInc)
    (h:tetType t=tetType u) :
    tetraLocalReadout q (fun f=>pullback q f*ᵥz) t=
      tetraLocalReadout q (fun f=>pullback q f*ᵥz) u := by
  rw [actual_tetra_readout,actual_tetra_readout]
  funext i
  cases i with
  | inl j=>
    simp only [physicalTetReadout,h]
    have htri : triType (tetraFaceTri t j)=triType (tetraFaceTri u j) := by
      rw [(actual_tetra_face t j).1,(actual_tetra_face u j).1,h]
    have hslot:triSlot (tetraFaceTri t j)=triSlot (tetraFaceTri u j) := by
      unfold triSlot triIndex
      rw [htri]
    rw [hslot]
  | inr j=>simp [physicalTetReadout,tetSlot,h]

#print axioms actual_tetra_face
#print axioms actual_tetra_readout
#print axioms actual_translated_tetra_readout_equal
end
end LQG.Continuum.EPRLNativeSewnIncidence
