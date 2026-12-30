import LQG.Continuum.EPRLNativeFixedAreaInverse
import LQG.Continuum.EPRLNativeAreaDifferential

/-! The actual selected flag pins exactly the ten independent
interval rod coordinates, even at every Bloch character. Thus the
fixed-area kernel is obtained by restricting the actual full metric
loss kernel, rather than postulating its five-dimensional form. -/
namespace LQG.Continuum.EPRLNativeFixedAreaInverse
noncomputable section
open EPRLBulkGeometricPencil EPRLNativeAreaJacobian EPRLFixedAreaComplement
open Matrix Complex Finset
open scoped Matrix BigOperators ComplexConjugate
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Selected := Fin 10 → ℂ
abbrev FullSlots := Fin 10 ⊕ Slots
abbrev FullVector := FullSlots → ℂ
abbrev FullHessian := Matrix FullSlots FullSlots ℂ

def pinnedOrder : List Nat := [0,1,2,3]
-- Obtain the archived actual first certificate, not a new rank assertion.
def actualPinnedCert : Cert := certificates[0]!.2
lemma actualPinnedMem : (pinnedOrder,actualPinnedCert)∈certificates := by decide +kernel

def selectedMask (i:Fin 10) : Nat :=
  let (a,b):=ed[i.val]!
  (vertices pinnedOrder)[b]!-(vertices pinnedOrder)[a]!
def selectedBase (i:Fin 10) : Nat := (vertices pinnedOrder)[(ed[i.val]!).1]!
def pinnedPair (i:Fin 10) : Nat×Nat :=
  let (a,b,c):=tr[i.val]!
  ((vertices pinnedOrder)[b]!-(vertices pinnedOrder)[a]!,
    (vertices pinnedOrder)[c]!-(vertices pinnedOrder)[b]!)
def pinnedBase (i:Fin 10) : Nat := (vertices pinnedOrder)[(tr[i.val]!).1]!

theorem actual_pinning_masks :
    ((List.finRange 10).map selectedMask).Nodup ∧
    ((List.finRange 10).map selectedMask).toFinset=chosenRods.toFinset ∧
    ((List.finRange 10).map pinnedPair)=pinTriangles := by decide +kernel

def basePhase (q:Torus) (b:Nat) : ℂ := ∏ i:Fin 4, if b.testBit i.val then (q i:ℂ) else 1
lemma basePhase_ne_zero (q:Torus) (b:Nat) : basePhase q b≠0 := by
  unfold basePhase
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>by split <;> simp)

def selectedLocal (q:Torus) (x:Selected) (i:Fin 10) : ℂ := basePhase q (selectedBase i)*x i

def pinnedAreaDenom (i:Fin 10) : ℝ := 1296*Real.sqrt (let (a,b,c):=tr[i.val]!
  heronRad (nativeSquaredR pinnedOrder a b) (nativeSquaredR pinnedOrder a c) (nativeSquaredR pinnedOrder b c))
lemma pinnedAreaDenom_pos (i:Fin 10) : 0<pinnedAreaDenom i := by
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (native_heron_rad_pos pinnedOrder actualPinnedCert actualPinnedMem i))

/-- Basepoint Fourier convention: the chosen flag's actual interval
rods enter with their true starting-vertex phase; undo the pinned
triangle's own basepoint phase after the true local area derivative. -/
def actualPinnedReadout (q:Torus) (x:Selected) (i:Fin 10) : ℂ :=
  ((areaMatrixR pinnedOrder).map Complex.ofReal *ᵥ selectedLocal q x) i /
    ((pinnedAreaDenom i:ℂ)*basePhase q (pinnedBase i))

theorem actual_pinned_zero (q:Torus) (x:Selected) (hz:actualPinnedReadout q x=0) : x=0 := by
  let M : Matrix (Fin 10) (Fin 10) ℂ := (areaMatrixR pinnedOrder).map Complex.ofReal
  have hdet:M.det≠0:=by
    have hR := native_area_det_real pinnedOrder actualPinnedCert actualPinnedMem
    change ((Complex.ofRealHom).mapMatrix (areaMatrixR pinnedOrder)).det≠0
    rw [←RingHom.map_det]
    change (((areaMatrixR pinnedOrder).det:ℝ):ℂ) ≠ 0
    exact_mod_cast hR
  have hMv : M*ᵥselectedLocal q x=0 := by
    funext i
    have hi:=congrFun hz i
    change (M*ᵥselectedLocal q x) i / ((pinnedAreaDenom i:ℂ)*basePhase q (pinnedBase i))=0 at hi
    exact (div_eq_zero_iff.mp hi).resolve_right (mul_ne_zero (by exact_mod_cast (pinnedAreaDenom_pos i).ne') (basePhase_ne_zero q _))
  have hs : selectedLocal q x=0 := Matrix.mulVec_injective_of_det_ne_zero hdet (hMv.trans (Matrix.mulVec_zero _).symm)
  funext i
  have hi:=congrFun hs i
  change basePhase q (selectedBase i)*x i=0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (basePhase_ne_zero q _)

#print axioms actual_pinning_masks
#print axioms actual_pinned_zero
end
end LQG.Continuum.EPRLNativeFixedAreaInverse
