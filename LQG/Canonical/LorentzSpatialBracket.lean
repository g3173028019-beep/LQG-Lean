import LQG.Canonical.LorentzClosure

/-! In the Lorentz Lie algebra, two boosts generate *minus* a rotation.
This is the origin of the relative sign in the scalar constraint; the
Lorentzian K∧K term is not an independently chosen replacement. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def packCLM : End→L[ℝ]Bivector :=
  LinearMap.toContinuousLinearMap ({
    toFun := pack
    map_add' := pack_add
    map_smul' := pack_smul
    } : End→ₗ[ℝ]Bivector)

def boostCLM : End→L[ℝ]V3 :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun M=>(pack M).1
    map_add' := fun A B=>congrArg Prod.fst (pack_add A B)
    map_smul' := fun r A=>congrArg Prod.fst (pack_smul r A)
    } : End→ₗ[ℝ]V3)

def spinCLM : End→L[ℝ]V3 :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun M=>(pack M).2
    map_add' := fun A B=>congrArg Prod.snd (pack_add A B)
    map_smul' := fun r A=>congrArg Prod.snd (pack_smul r A)
    } : End→ₗ[ℝ]V3)

theorem pack_comm (X Y : Bivector) :
    pack ((endOf X).comp (endOf Y)-(endOf Y).comp (endOf X)) =
    (X.2 ⨯₃ Y.1+X.1 ⨯₃ Y.2, X.2 ⨯₃ Y.2-X.1 ⨯₃ Y.1) := by
  have h (i j : Idx) :
      ((endOf X).comp (endOf Y)-(endOf Y).comp (endOf X)) (dir j) i =
       (block X*block Y-block Y*block X) i j := by
    change ((block X)*ᵥ((block Y)*ᵥ dir j)) i-((block Y)*ᵥ((block X)*ᵥ dir j)) i=_
    rw [mulVec_mulVec,mulVec_mulVec]; simp [dir]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [pack,toSpace,h,Matrix.mul_apply,Fin.sum_univ_four,block,cross_apply] <;> ring

theorem packed_curvature (W : Conn) (x : V) (a b : Idx)
    (hs : MetricConnectionAt W x) :
    pack (curv W a b x) =
      pack (pD a (W b) x)-pack (pD b (W a) x)+
      (spinCLM (W a x) ⨯₃ boostCLM (W b x)+boostCLM (W a x) ⨯₃ spinCLM (W b x),
       spinCLM (W a x) ⨯₃ spinCLM (W b x)-boostCLM (W a x) ⨯₃ boostCLM (W b x)) := by
  let A:=W a x
  let B:=W b x
  have c:=pack_comm (pack A) (pack B)
  rw [pack_faithful_lorentz A (hs a),pack_faithful_lorentz B (hs b)] at c
  have r : curv W a b x=pD a (W b) x-pD b (W a) x+(A.comp B-B.comp A) := by
    dsimp [curv,A,B]; abel
  rw [r,pack_add]
  change packCLM (pD a (W b) x-pD b (W a) x)+_=_
  rw [map_sub,c]; rfl

#print axioms pack_comm
#print axioms packed_curvature
end
end LQG.Canonical.Cartan4
