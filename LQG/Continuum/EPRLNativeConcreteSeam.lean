import LQG.Continuum.EPRLNativeConcreteTetraAreas
import LQG.Continuum.EPRLNativeIntrinsicRodKernel

/-! Actual local five-Gram chart and physical cofactor kernel are
applied to every true translated tetrahedron, including complex
Bloch perturbations. No separate intrinsic seam injectivity premise. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout EPRLNativeFluxGramReadout
open Matrix Finset
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem complexReadout_smul (r:R6) (c:ℂ) (x:C6) :
    complexReadout r (c•x)=c•complexReadout r x := by
  have hr : (fun i=>(c*x i).re)=c.re•(fun i=>(x i).re)-c.im•(fun i=>(x i).im) := by
    funext i;simp [Complex.mul_re,Pi.smul_apply,smul_eq_mul]
  have hi : (fun i=>(c*x i).im)=c.re•(fun i=>(x i).im)+c.im•(fun i=>(x i).re) := by
    funext i;simp [Complex.mul_im,Pi.smul_apply,smul_eq_mul] <;> ring
  funext s
  change (realReadout r (fun i=>(c*x i).re) s:ℂ)+Complex.I*(realReadout r (fun i=>(c*x i).im) s:ℂ)=_
  rw [hr,hi,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  change _=c*complexReadout r x s
  have hc : (c.re:ℂ)+Complex.I*(c.im:ℂ)=c := by rw [mul_comm Complex.I,Complex.re_add_im]
  calc
    _ = ((c.re:ℂ)+Complex.I*(c.im:ℂ))*complexReadout r x s := by
      unfold complexReadout
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [hc]

/-- The actual four local triangle area readouts, using the exact
opposite-vertex convention, and five selected normalized Gram rows
are one concrete intrinsic cofactor derivative on the six physical
rod entries. The whole tetra readout is translated by its own phase. -/
theorem actual_concrete_tetra_readout (q:Torus) (x:RodInc→ℂ) (t:TetInc) (s:Read) :
    complexReadout (tetBaseSquared (tetType t))
      (fun k=>x (tetRodInc t k)/basePhase q (tetBase t)) s =
    tetraLocalReadout q (localReadoutArray (nativeLocalMetric concreteNativeShape) x) t
      (match s with | .inl i=>.inl (oppIndex i) | .inr j=>.inr j) := by
  let f:=localTetFlag t
  let a:=localTetIdx t
  let p:Selected:=fun i=>x (rodInc f i)
  have hvec:(fun k=>x (tetRodInc t k)/basePhase q (tetBase t))=
      (basePhase q (tetBase t))⁻¹ • intrinsicLocalRods p a := by
    funext k
    simp [tetRodInc,p,f,a,intrinsicLocalRods,div_eq_mul_inv,mul_comm]
  rw [hvec,complexReadout_smul]
  cases s with
  | inl i=>
    change (basePhase q (tetBase t))⁻¹ * complexReadout (tetBaseSquared (tetType t)) (intrinsicLocalRods p a) (.inl i)=_
    have hArea:=actual_intrinsic_complex_area_row f a i p
    rw [show tetInc f a=t from local_tet_split t] at hArea
    rw [hArea]
    change (basePhase q (tetBase t))⁻¹ * localHeron f p (localFaceIx f a i)=
      (localHeron f p (tetraFaceLocal t (oppIndex i)))/basePhase q (tetBase t)
    rw [localFaceIx,show tetInc f a=t from local_tet_split t,div_eq_mul_inv,mul_comm]
  | inr j=>
    change (basePhase q (tetBase t))⁻¹ * complexReadout (tetBaseSquared (tetType t)) (intrinsicLocalRods p a) (.inr j)=
      concreteNativeShape f p (a,j)/basePhase q (tetBase t)
    unfold concreteNativeShape
    rw [show tetInc f a=t from local_tet_split t,div_eq_mul_inv,mul_comm]

-- Every actual tetrahedral rod occurs in its own six sorted local slots.
private theorem actual_local_tet_rod_cover : ∀ f:Fin 24,∀ a:Fin 5,∀ i:Fin 10,
    containsRod (tetInc f a) (rodInc f i) → ∃ k:Fin 6,localTetRodIdx a k=i := by decide +kernel

theorem actual_tet_rod_cover (t:TetInc) (i:RodInc) (hi:containsRod t i) : ∃ k:Fin 6,tetRodInc t k=i := by
  let f:=localTetFlag t;let a:=localTetIdx t;let j:=localTriIdx i
  have hT : tetInc f a=t:=local_tet_split t
  have hR : rodInc f j=i:=by
    have he : localTriFlag i=f := by apply Fin.ext;exact hi.1.symm
    rw [←he]
    exact local_tri_split i
  have hc:containsRod (tetInc f a) (rodInc f j):=by rwa [hT,hR]
  obtain ⟨k,hk⟩:=actual_local_tet_rod_cover f a j hc
  refine ⟨k,?_⟩
  change rodInc f (localTetRodIdx a k)=i
  rw [hk,hR]

private theorem actual_tet_type_positive : ∀ ty∈tetTypes,0<ty.1 ∧ 0<ty.2.1 ∧ 0<ty.2.2 := by decide +kernel

/-- The pair of a rod's basepoint offset and its actual mask uniquely
identifies that one of the six rods within a genuine tetrahedron. -/
theorem actual_tet_rod_keys_unique (ty:Nat×Nat×Nat) (ht:ty∈tetTypes) (k l:Fin 6)
    (hbase:tetRodOffset ty k=tetRodOffset ty l) (hmask:tetRodMask ty k=tetRodMask ty l) : k=l := by
  obtain ⟨ha,hb,hc⟩:=actual_tet_type_positive ty ht
  fin_cases k <;> fin_cases l <;>
    simp [tetRodOffset,tetRodMask,typeVertices,sharedTetRod] at hbase hmask ⊢ <;> omega

/-- Actual seam local intrinsic readout is injective on all true
complexified rod coefficients; applied to arbitrary genuine shared
rod slots it proves the exact former tetraInjective input. -/
theorem actual_concrete_tetra_injective (q:Torus) (x:RodInc→ℂ)
    (i j:RodInc) (t u:TetInc) (h:sharedRod i j t u)
    (hread:tetraLocalReadout q (localReadoutArray (nativeLocalMetric concreteNativeShape) x) t=
      tetraLocalReadout q (localReadoutArray (nativeLocalMetric concreteNativeShape) x) u) :
    x i/basePhase q (tetBase t)=x j/basePhase q (tetBase u) := by
  obtain ⟨k,hk⟩:=actual_tet_rod_cover t i h.1
  obtain ⟨l,hl⟩:=actual_tet_rod_cover u j h.2.1
  have hType:=h.2.2.1
  have ht:tetType t∈tetTypes:=native_shared_type_census.2.2.2.2.2 t
  have hb1:=actual_tetra_rod_incidence t k
  have hb2:=actual_tetra_rod_incidence u l
  rw [hk] at hb1
  rw [hl] at hb2
  have hbase:tetRodOffset (tetType t) k=tetRodOffset (tetType t) l := by
    have hh:=h.2.2.2.1
    rw [hb1.2.2,hb2.2.2,←hType] at hh
    omega
  have hmask:tetRodMask (tetType t) k=tetRodMask (tetType t) l:=by
    rw [←hb1.2.1,h.2.2.2.2,hb2.2.1,hType]
  have hkl:=actual_tet_rod_keys_unique _ ht k l hbase hmask
  have hRead:complexReadout (tetBaseSquared (tetType t)) (fun k=>x (tetRodInc t k)/basePhase q (tetBase t))=
      complexReadout (tetBaseSquared (tetType t)) (fun k=>x (tetRodInc u k)/basePhase q (tetBase u)) := by
    funext s
    rw [actual_concrete_tetra_readout, hType,actual_concrete_tetra_readout,hread]
  have he:=actual_complex_intrinsic_injective _ (actual_tetra_det_positive _ ht) (actual_tetra_area_positive _ ht) hRead
  have hh:=congrFun he k
  rw [hk,hkl,hl] at hh
  exact hh

#print axioms actual_concrete_tetra_readout
#print axioms actual_concrete_tetra_injective
end
end LQG.Continuum.EPRLNativeSewnIncidence
