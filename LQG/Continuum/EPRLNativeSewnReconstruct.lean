import LQG.Continuum.EPRLNativeSewnSlotMap

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def triRepresentatives : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 40, 11, 31, 60, 61, 16, 71, 62, 13, 86, 26, 121, 87, 27, 122, 23, 33, 24, 83, 84, 99, 39, 167, 19, 107, 47, 182, 43, 53, 44, 103, 18, 104, 15, 98, 38, 164, 35, 95]
def tetRepresentatives : List Nat := [4, 9, 3, 14, 19, 13, 2, 24, 29, 23, 7, 17, 34, 39, 33, 44, 0, 43, 32, 54, 5, 53, 37, 47, 1, 6, 64, 40, 63, 74, 10, 73, 62, 45, 15, 83, 67, 77, 11, 16, 41, 46, 80, 50, 93, 85, 20, 103, 92, 55, 25, 113, 97, 107, 21, 26, 51, 56, 81, 86]

def triRep (i:Fin 50) : TriInc := Fin.ofNat 240 triRepresentatives[i.val]!
def tetRep (i:Fin 60) : TetInc := Fin.ofNat 120 tetRepresentatives[i.val]!

theorem native_tri_rep : ∀ i:Fin 50,triIndex (triRep i)=i.val := by decide +kernel
theorem native_tet_rep : ∀ i:Fin 60,tetSlot (tetRep i)=i := by decide +kernel

def localTriFlag (t:TriInc) : Fin 24 := ⟨t.val/10,by omega⟩
def localTriIdx (t:TriInc) : Fin 10 := ⟨t.val%10,Nat.mod_lt _ (by decide)⟩
def localTetFlag (t:TetInc) : Fin 24 := ⟨t.val/5,by omega⟩
def localTetIdx (t:TetInc) : Fin 5 := ⟨t.val%5,Nat.mod_lt _ (by decide)⟩

lemma local_tri_split (t:TriInc) : triInc (localTriFlag t) (localTriIdx t)=t := by
  apply Fin.ext
  change (10*(t.val/10)+t.val%10)%240=t.val
  have h:=Nat.div_add_mod t.val 10
  have hlt:=t.isLt
  omega
lemma local_tet_split (t:TetInc) : tetInc (localTetFlag t) (localTetIdx t)=t := by
  apply Fin.ext
  change (5*(t.val/5)+t.val%5)%120=t.val
  have h:=Nat.div_add_mod t.val 5
  have hlt:=t.isLt
  omega

def slotRep : FullSlots→Fin 24×LocalSlot
  | .inl i=>let t:=triRep ⟨i.val,by omega⟩; (localTriFlag t,.inl (localTriIdx t))
  | .inr (.inl i)=>let t:=triRep ⟨10+i.val,by omega⟩; (localTriFlag t,.inl (localTriIdx t))
  | .inr (.inr (i,j))=>let t:=tetRep i; (localTetFlag t,.inr (localTetIdx t,j))

/-- Every one of the 350 shared physical slots is read by a genuine
native flag. The representatives are checked against the actual
triangle/tetrahedron incidence, not synthetic additional rows. -/
theorem actual_slot_representative (s:FullSlots) :
    globalSlot (slotRep s).1 (slotRep s).2=s := by
  rcases s with (i|i|⟨i,j⟩)
  · let t:=triRep ⟨i.val,by omega⟩
    have ht:=native_tri_rep ⟨i.val,by omega⟩
    change triIndex t=i.val at ht
    change triSlot (triInc (localTriFlag t) (localTriIdx t))=.inl i
    rw [local_tri_split,triSlot,ht]
    simp
  · let t:=triRep ⟨10+i.val,by omega⟩
    have ht:=native_tri_rep ⟨10+i.val,by omega⟩
    change triIndex t=10+i.val at ht
    change triSlot (triInc (localTriFlag t) (localTriIdx t))=.inr (.inl i)
    rw [local_tri_split,triSlot,ht]
    simp
  · change Sum.inr (Sum.inr (tetSlot (tetInc (localTetFlag (tetRep i)) (localTetIdx (tetRep i))),j))=_
    rw [local_tet_split,native_tet_rep]

def localReadoutArray (L:Fin 24→Selected→LocalVector) (x:RodInc→ℂ)
    (f:Fin 24) : LocalVector := L f (fun i=>x (rodInc f i))

/-- Actual full spin/shape metric coordinate map, reconstructing each
shared physical slot from its TRUE representative local geometric
rod differential and removing its translated basepoint phase. -/
def actualGlobalMetric (q:Torus) (L:Fin 24→Selected→LocalVector) (y:RodType→ℂ) : FullVector :=
  fun s=>let (f,i):=slotRep s
    localReadoutArray L (localRodArray q y) f i/basePhase q (localBase f i)

/-- When the local physical geometric readouts agree on each common
translated tetrahedron, every global null vector is read by one
actual 15-rod geometry. Finite edge-star gluing, phase routing and
all 350 shared-slot reconstruction are actual deductions here. -/
theorem actual_global_metric_nullspace (q:Torus) (Q:Fin 24→LocalQ)
    (L:Fin 24→Selected→LocalVector) (z:FullVector)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=L f x)
    (sharedReadout:∀ x:RodInc→ℂ,
      (∀ f,pullback q f*ᵥz=localReadoutArray L x f)→
      ∀ i j t u,sharedRod i j t u→normalizedRod q x i=normalizedRod q x j)
    (hz:fullNegativeHermitian (sewnHessian q Q) z=0) :
    ∃ y:RodType→ℂ,z=actualGlobalMetric q L y := by
  have hLocal:∀ f:Fin 24,∃ x:Selected,pullback q f*ᵥz=L f x := by
    intro f
    exact localKernel f _ ((actual_sewn_loss_zero q Q z localNonnegative).mp hz f)
  choose W hW using hLocal
  let x:RodInc→ℂ:=fun i=>W (localTriFlag i) (localTriIdx i)
  have hDecode:∀ f:Fin 24,pullback q f*ᵥz=localReadoutArray L x f := by
    intro f
    rw [hW]
    unfold localReadoutArray
    congr 1
    funext i
    have hf:f.val<24:=f.isLt
    have hi:i.val<10:=i.isLt
    have hb:10*f.val+i.val<240:=by omega
    have he1:localTriFlag (rodInc f i)=f:=by
      apply Fin.ext
      change ((10*f.val+i.val)%240)/10=f.val
      omega
    have he2:localTriIdx (rodInc f i)=i:=by
      apply Fin.ext
      change ((10*f.val+i.val)%240)%10=i.val
      omega
    rw [show x (rodInc f i)=W (localTriFlag (rodInc f i)) (localTriIdx (rodInc f i)) from rfl,he1,he2]
  obtain ⟨y,hy⟩:=actual_sewn_bloch_rods q x (sharedReadout x hDecode)
  refine ⟨y,?_⟩
  funext s
  let r:=slotRep s
  have hh:=congrFun (hDecode r.1) r.2
  rw [pullback_apply,actual_slot_representative] at hh
  change basePhase q (localBase r.1 r.2)*z s=localReadoutArray L x r.1 r.2 at hh
  rw [hy] at hh
  change z s=localReadoutArray L (localRodArray q y) r.1 r.2/basePhase q (localBase r.1 r.2)
  exact (eq_div_iff (basePhase_ne_zero q _)).2 (by rw [mul_comm];exact hh)

#print axioms actual_slot_representative
#print axioms actual_global_metric_nullspace
end
end LQG.Continuum.EPRLNativeSewnIncidence
