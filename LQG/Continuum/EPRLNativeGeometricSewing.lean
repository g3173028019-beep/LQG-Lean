import LQG.Continuum.EPRLNativeActualGlobalInverse
import LQG.Continuum.EPRLNativeOriginalHingeSource

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLFixedAreaComplement
open EPRLNativeWedgeDerivative EPRLBulkGeometricPencil
open EPRLFixedAreaComplement.MicroscopicStencil
open EPRLNativeHingeDerivative EPRLNativeOriginalHingeSource
open Matrix Finset Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def translatedFlag (f:Fin 24) (i:Fin 10):Flag :=
  flag (pneg (maskPoint (triBase (triInc f i)))) (localOrder f)

def localWedgeCoeff (f:Fin 24) (i j:Fin 10):Rat :=
  let r:=triType (triInc f i)
  let F:=translatedFlag f i
  let (a,b):=ed[j.val]!
  clearedWedge (wedgeDataI r.1 r.2 F) (baryI F.order a) (baryI F.order b)

def rodCharOffset (f:Fin 24) (i j:Fin 10):Point :=
  padd (maskPoint (rodBase (rodInc f j))) (pneg (maskPoint (triBase (triInc f i))))

def localGeometricTerm (f:Fin 24) (i j:Fin 10) (k:Fin 5):Term :=
  ⟨k.val,rodCharOffset f i j,localWedgeCoeff f i j⟩

def geometricTermList (r:Fin 40):List Term :=
  (List.finRange 24).flatMap fun f=>
    (List.finRange 10).flatMap fun i=>
      if triType (triInc f i)=realRow r then
        (List.finRange 10).filterMap fun j=>
          match rodSplit (Fin.ofNat 15 (rodMask (rodInc f j)-1)) with
          | .inl _=>none
          | .inr k=>some (localGeometricTerm f i j k)
      else []

/-- Exact native translated simplex, optical rod and signed wedge
coefficient enumeration of the actual sewn spin row. This checks the
original incidence data, not an inferred equality from rank. -/
theorem actual_native_sewn_stencil :
    ∀ r:Fin 40,normalized (geometricTermList r)=expectedRow (realRow r) := by decide +kernel

def pointCharacter (q:Torus) (p:Point):ℂ :=
  (q 0:ℂ)^p.a*(q 1:ℂ)^p.b*(q 2:ℂ)^p.c*(q 3:ℂ)^p.d

theorem pointCharacter_mask (q:Torus) (b:Nat) (hb:b<16):
    pointCharacter q (maskPoint b)=basePhase q b := by
  have h (i:Fin 16):pointCharacter q (maskPoint i.val)=basePhase q i.val := by
    fin_cases i <;> norm_num [pointCharacter,maskPoint,bm,basePhase,Fin.prod_univ_four,Nat.testBit,Nat.shiftRight_eq_div_pow] <;> ring
  exact h ⟨b,hb⟩

theorem pointCharacter_add (q:Torus) (p x:Point):
    pointCharacter q (padd p x)=pointCharacter q p*pointCharacter q x := by
  unfold pointCharacter padd
  simp only [zpow_add₀ (Circle.coe_ne_zero (q 0)),zpow_add₀ (Circle.coe_ne_zero (q 1)),
    zpow_add₀ (Circle.coe_ne_zero (q 2)),zpow_add₀ (Circle.coe_ne_zero (q 3))]
  ring

theorem pointCharacter_neg (q:Torus) (p:Point):pointCharacter q (pneg p)=(pointCharacter q p)⁻¹ := by
  unfold pointCharacter pneg
  simp only [_root_.zpow_neg,_root_.mul_inv_rev]
  ring

theorem rod_tri_base_bound : (∀ f:Fin 24,∀ i:Fin 10,triBase (triInc f i)<16) ∧
    (∀ f:Fin 24,∀ j:Fin 10,rodBase (rodInc f j)<16) := by decide +kernel

theorem actual_rod_charOffset (q:Torus) (f:Fin 24) (i j:Fin 10):
    pointCharacter q (rodCharOffset f i j)=
    basePhase q (rodBase (rodInc f j))/basePhase q (triBase (triInc f i)) := by
  unfold rodCharOffset
  rw [pointCharacter_add,pointCharacter_neg,pointCharacter_mask q _ (rod_tri_base_bound.2 f j),
    pointCharacter_mask q _ (rod_tri_base_bound.1 f i),div_eq_mul_inv]

theorem actual_row_mem (r:Fin 40):realRow r∈actualRows:=by
  have h:∀ r:Fin 40,realRow r∈actualRows:=by decide +kernel
  exact h r

theorem actual_sewn_stencil_eval (q:Torus) (x:Rods) (r:Fin 40):
    termsEval (q 0) (q 1) (q 2) (q 3) (rodVal (x 0) (x 1) (x 2) (x 3) (x 4))
       (geometricTermList r)=
      D (q 0) (q 1) (q 2) (q 3) (x 0) (x 1) (x 2) (x 3) (x 4) (realRow r) := by
  rw [←normalized_preserves_eval,actual_native_sewn_stencil,expected_evaluates _ (actual_row_mem r)]

#print axioms actual_native_sewn_stencil
#print axioms actual_rod_charOffset
#print axioms actual_sewn_stencil_eval
end
end LQG.Continuum.EPRLNativeSewnIncidence
