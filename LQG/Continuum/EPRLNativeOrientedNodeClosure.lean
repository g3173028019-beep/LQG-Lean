import LQG.Continuum.EPRLNativeNodeClosure
namespace LQG.Continuum.EPRLNativeNodeClosure
noncomputable section
open LQG.SpinFoam
open LQG.SpinFoam.Benchmark (mink)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeCriticalFrames
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem native_face_oriented_rest (f : Flag) (hf : f∈nativeFlags)
    (i j : Tet) (hij : i<j) :
    ∃ z xi eta : Spinor,
      z≠(0,0) ∧ sizeSq xi=1 ∧ sizeSq eta=1 ∧
      lorentzRatio (nativeFrame f hf i) (nativeFrame f hf j) z xi eta=1 ∧
      sizeSq (transport (nativeFrame f hf j) z)/sizeSq (transport (nativeFrame f hf i) z)=pairRatio f i j ∧
      (∀ v,tangentGap (nativeFrame f hf i) (nativeFrame f hf j) z v=0) ∧
      (∀ k,restAxis (nativeFrame f hf i) k (boostGram (nativeFrame f hf j))=
              pairSin f i j*boundaryAxis k xi ∧
           restAxis (nativeFrame f hf j) k (boostGram (nativeFrame f hf i))=
              pairSin f i j*boundaryAxis k eta) := by
  let X:=nativeFrame f hf i
  let Y:=nativeFrame f hf j
  let q:=pairRatio f i j
  obtain ⟨hq,hqinv⟩ := ratio_components f hf i j hij
  change q⁻¹=pairCos f i j-pairSin f i j at hqinv
  have ht : (boostGram (X⁻¹*Y)).trace=(q:ℂ)+(q:ℂ)⁻¹ := by
    rw [relative_trace_from_normals]
    change ( (boostGram X).adjugate*boostGram Y ).trace=_
    rw [show boostGram X=hermitianFour (futureUnit (node f i)) from flagFrame_gram ..,
        show boostGram Y=hermitianFour (futureUnit (node f j)) from flagFrame_gram ..,
        normal_trace_pair]
    rw [show -2*mink (futureUnit (node f i)) (futureUnit (node f j))=2*pairCos f i j by unfold pairCos; ring]
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  obtain ⟨z,xi,eta,hz,hxi,heta,hsat,hratio,hcrit,_,_⟩ := geometric_face_exists X Y q hq ht
  refine ⟨z,xi,eta,hz,hxi,heta,hsat,hratio,hcrit,?_⟩
  intro k
  have hC : boostC q=(pairCos f i j:ℂ) := by
    unfold boostC
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  have hS : boostS q=(pairSin f i j:ℂ) := by
    unfold boostS
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  exact rest_face_components X Y hz hxi heta hsat hcrit q hratio _ _ hC hS k


theorem actual_native_oriented_node_closure (f : Flag) (hf : f∈nativeFlags) :
    ∃ z xi eta : Face→Spinor,
      (∀ e,z e≠(0,0) ∧ sizeSq (xi e)=1 ∧ sizeSq (eta e)=1 ∧
        lorentzRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2)
          (z e) (xi e) (eta e)=1 ∧
        sizeSq (transport (nativeFrame f hf e.val.2) (z e))/sizeSq (transport (nativeFrame f hf e.val.1) (z e))=pairRatio f e.val.1 e.val.2 ∧
        ∀ v,tangentGap (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (z e) v=0) ∧
      ∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
        else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0)=0 := by
  choose z xi eta hz hx he hsat hratio hcrit hrest using fun e:Face=>native_face_oriented_rest f hf e.val.1 e.val.2 e.property
  refine ⟨z,xi,eta,fun e=>⟨hz e,hx e,he e,hsat e,hratio e,hcrit e⟩,?_⟩
  intro a k
  let W (b:Tet):ℝ := signedWeight (node f b)
  let R (b:Tet):ℝ := restAxis (nativeFrame f hf a) k (boostGram (nativeFrame f hf b))
  have hself : W a*R a=0 := by simp [R,rest_self]
  have hsum := congrArg (restAxis (nativeFrame f hf a) k) (native_bary_gram f hf)
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hsum
  change (∑ b:Tet,W b*R b)=0 at hsum
  have hterm (e:Face) :
      (if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
        else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0) =
        W a/46656*(if e.val.1=a then W e.val.2*R e.val.2
          else if e.val.2=a then W e.val.1*R e.val.1 else 0) := by
    have ha := physical_area_weight f hf e.val.1 e.val.2 e.property
    have harea : physicalArea f e.val.1 e.val.2 =
        W e.val.1*W e.val.2*pairSin f e.val.1 e.val.2/46656 := by
      dsimp [W]
      linarith
    by_cases h1:e.val.1=a
    · rw [if_pos h1,if_pos h1,harea]
      have hR : R e.val.2=pairSin f e.val.1 e.val.2*boundaryAxis k (xi e) := by
        dsimp [R]
        rw [←h1]
        exact (hrest e k).1
      rw [hR,←h1]
      ring
    · by_cases h2:e.val.2=a
      · rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2,harea]
        have hR : R e.val.1=pairSin f e.val.1 e.val.2*boundaryAxis k (eta e) := by
          dsimp [R]
          rw [←h2]
          exact (hrest e k).2
        rw [hR,←h2]
        ring
      · simp [h1,h2]
  simp only [hterm,←Finset.mul_sum]
  rw [nodeSumNeighbors a (fun b=>W b*R b) hself,hsum,mul_zero]


#print axioms native_face_oriented_rest
#print axioms actual_native_oriented_node_closure
end
end LQG.Continuum.EPRLNativeNodeClosure
