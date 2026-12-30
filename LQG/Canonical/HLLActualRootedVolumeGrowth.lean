import LQG.Canonical.HLLActualCutHolonomyDelta
import LQG.Canonical.HLLVectorWordGrowth

/-! The actual full rooted AL volume commutator on the finite Haar
spin-network span has the required linear growth for both the forward
word and its genuine reverse. Use the true rectangular h cut, and
the original adjoint pairing to control the reverse word. -/
namespace LQG.Canonical.HLLActualRootedVolumeGrowth
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Geometry.ActualVolume LQG.Geometry.ActualAL
open HLLActualCutHolonomyDelta HLLActualFullCutMaps HLLActualRawMagneticAlgebra HLLActualCubicGrowth
open HLLActualGaussSpinCore HLLActualALVolumeWord HLLActualHaarHolonomyWord HLLActualHolonomyBandGrowth
open HLLActualSpinCutProjection HLLClosedGraphCutLimit HLLVectorWordGrowth HLLNativeFiniteWords ReducedDustSpinCore
open scoped InnerProductSpace
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {b : HilbertBasis I ℂ H} (cap : I→ℕ)

theorem reverse_growth (W : Word b) (r : ℕ) (C : ℝ) (hc : 0≤C)
    (hf : ∀ J (x : spinCore b),x.val∈cut b cap J → (W.forward x).val∈cut b cap (J+r))
    (hb : ∀ J (x : spinCore b),x.val∈cut b cap J → (W.backward x).val∈cut b cap (J+r))
    (hn : ∀ J (x : spinCore b),x.val∈cut b cap J → ‖(W.forward x : H)‖≤C*(1+(J:ℝ))*‖x.val‖) :
    Growth cap 1 W := by
  refine ⟨r,C*(1+r),by positivity,?_⟩
  intro J x hx
  have hplus : (1:ℝ)+(J:ℝ)≤(1+(r:ℝ))*(1+(J:ℝ)) := by
    nlinarith [show 0≤(r:ℝ)*(J:ℝ) by positivity,show 0≤(r:ℝ) by positivity]
  have hplus' : (1:ℝ)+(J+r:ℕ)≤(1+(r:ℝ))*(1+(J:ℝ)) := by
    push_cast
    nlinarith [show 0≤(r:ℝ)*(J:ℝ) by positivity]
  have hcoeff : C*(1+J:ℝ)≤C*(1+r:ℝ)*(1+J) := by
    simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left hplus hc
  have hfN := (hn J x hx).trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  refine ⟨hf J x hx,hb J x hx,by simpa using hfN,?_⟩
  let y := W.backward x
  have hy := hb J x hx
  have hp := W.pairing y x
  change inner ℂ (W.forward y:H) x.val = inner ℂ y.val y.val at hp
  have he : ‖y.val‖^2=‖inner ℂ (W.forward y:H) x.val‖ := by
    rw [hp,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  have hnY := hn (J+r) y hy
  have hsq : ‖y.val‖^2≤C*(1+r)*(1+J)*‖x.val‖*‖y.val‖ := by
    calc
      _=‖inner ℂ (W.forward y:H) x.val‖ := he
      _≤‖(W.forward y:H)‖*‖x.val‖ := norm_inner_le_norm _ _
      _≤C*(1+(J+r:ℕ))*‖y.val‖*‖x.val‖ := mul_le_mul_of_nonneg_right hnY (norm_nonneg _)
      _≤C*((1+(r:ℝ))*(1+(J:ℝ)))*‖y.val‖*‖x.val‖ := by gcongr
      _=_ := by ring
  by_cases hy0 : ‖y.val‖=0
  · simp [y,hy0]
    positivity
  · have hypos : 0<‖y.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    change ‖y.val‖≤C*(1+r)*(1+J)^1*‖x.val‖
    rw [pow_one]
    exact le_of_mul_le_mul_right (by simpa [pow_two] using hsq) hypos

variable {E : Type} [Fintype E] [LinearOrder E]

def rootedComm (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V) (f : E) (i j : Fin 2) :
    Word (basis E) := HLLNativeFiniteWords.comm (volWord T κ) (entryWord f i j)

theorem rootedComm_forward_expr (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (f : E) (i j : Fin 2) (x : preCore (E:=E)) :
    (rootedComm κ T f i j).forward x=volMap T κ ((entryWord f i j).forward x)-
      (entryWord f i j).forward (volMap T κ x) := by
  simp [rootedComm,HLLNativeFiniteWords.comm,sub,add,HLLNativeFiniteWords.scale,comp,volWord,sub_eq_add_neg]

theorem rootedComm_backward_expr (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (f : E) (i j : Fin 2) (x : preCore (E:=E)) :
    (rootedComm κ T f i j).backward x=(entryWord f i j).backward (volMap T κ x)-
      volMap T κ ((entryWord f i j).backward x) := by
  simp [rootedComm,HLLNativeFiniteWords.comm,sub,add,HLLNativeFiniteWords.scale,comp,volWord,sub_eq_add_neg]

theorem volMap_cut (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V) (J : ℕ) (x : preCore (E:=E))
    (hx : x.val∈Cut E J) : (volMap T κ x).val∈Cut E J := by
  rw [←mMap_vol_eq]
  exact mMap_cut _ _ _ hx

theorem rootedComm_cut (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (f : E) (i j : Fin 2) (J : ℕ) (x : preCore (E:=E)) (hx : x.val∈Cut E J) :
    ((rootedComm κ T f i j).forward x).val∈Cut E (J+1) ∧
      ((rootedComm κ T f i j).backward x).val∈Cut E (J+1) := by
  have hv := volMap_cut κ T J x hx
  obtain ⟨ha,hb⟩ := entry_cut f i j J x hx
  obtain ⟨hc,hd⟩ := entry_cut f i j J (volMap T κ x) hv
  refine ⟨?_,?_⟩
  · rw [rootedComm_forward_expr,Submodule.coe_sub]
    exact Submodule.sub_mem _ (volMap_cut κ T (J+1) _ ha) hc
  · rw [rootedComm_backward_expr,Submodule.coe_sub]
    exact Submodule.sub_mem _ hd (volMap_cut κ T (J+1) _ hb)

theorem rootedComm_forward (κ c : ℝ) (hκ : 0≤κ) (hc : 0≤c) (spectral : FiniteRootIntegral κ c)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (f : E) (i j : Fin 2)
    (J : ℕ) (x : preCore (E:=E)) (hx : x.val∈Cut E J) :
    ‖((rootedComm κ T f i j).forward x).val‖ ≤
      (6*c*Real.sqrt ((LQG.Geometry.ActualAL.triples (ι:=E)).card*18*dBound))*((J:ℝ)+2)*‖x.val‖ := by
  let y : Cut E J := ⟨x.val,hx⟩
  let D := delta (entryCut J f i j) (vCut (J+1) κ T) (vCut J κ T)
  have h := actual_full_cut_volume_linear κ c hκ hc spectral J T f i j
  have he : (D y : Space E)=((rootedComm κ T f i j).forward x : Space E) := by
    change (mCut (J+1) (fun n=>Vop κ n T) (entryCut J f i j y):Space E) -
      (entryCut J f i j (mCut J (fun n=>Vop κ n T) y):Space E)=_
    rw [mCut_apply,cutInclusion_entryCut]
    change (mMap (fun n=>Vop κ n T) ((entryWord f i j).forward (cutInclusion (basis E) rawCap J y)):Space E)-
      ((entryWord f i j).forward (cutInclusion (basis E) rawCap J (mCut J (fun n=>Vop κ n T) y)):Space E)=_
    rw [cutInclusion_mCut,mMap_vol_eq,rootedComm_forward_expr,Submodule.coe_sub]
    rfl
  rw [←he]
  exact (D.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem rootedComm_growth (κ c : ℝ) (hκ : 0≤κ) (hc : 0≤c) (spectral : FiniteRootIntegral κ c)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (f : E) (i j : Fin 2) :
    Growth rawCap 1 (rootedComm κ T f i j) := by
  let C := 6*c*Real.sqrt ((LQG.Geometry.ActualAL.triples (ι:=E)).card*18*dBound)
  have hC : 0≤C := by dsimp [C];positivity
  refine reverse_growth rawCap _ 1 (2*C) (by positivity)
    (fun J x hx=>(rootedComm_cut κ T f i j J x hx).1)
    (fun J x hx=>(rootedComm_cut κ T f i j J x hx).2) ?_
  intro J x hx
  have h := rootedComm_forward κ c hκ hc spectral T f i j J x hx
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change C*(J+2)≤2*C*(1+(J:ℝ))
  nlinarith [mul_nonneg hC (show (0:ℝ)≤(J:ℝ) by positivity)]

#print axioms rootedComm_forward
#print axioms rootedComm_growth
end
end LQG.Canonical.HLLActualRootedVolumeGrowth
