import LQG.Continuum.EPRLNativeSchurLossAlgebra

/-! Complexification of the actual native geometric chart. The two
real original loss-null stationary lifts from the Schur theorem have
one genuine complex geometric rod direction. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout
open EPRLNativeSchurLossAlgebra Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 500000

theorem intrinsic_complex_add (r:R6) (x y:C6) :
    complexReadout r (x+y)=complexReadout r x+complexReadout r y := by
  have hR:(fun i=>((x+y) i).re)=(fun i=>(x i).re)+(fun i=>(y i).re):=by funext i;simp [Complex.add_re]
  have hI:(fun i=>((x+y) i).im)=(fun i=>(x i).im)+(fun i=>(y i).im):=by funext i;simp [Complex.add_im]
  funext i
  unfold complexReadout
  rw [hR,hI,map_add,map_add]
  simp only [Pi.add_apply,ofReal_add]
  ring

theorem concrete_shape_add (f:Fin 24) (x y:Selected):
    concreteNativeShape f (x+y)=concreteNativeShape f x+concreteNativeShape f y := by
  funext i
  unfold concreteNativeShape
  have he:intrinsicLocalRods (x+y) i.1=intrinsicLocalRods x i.1+intrinsicLocalRods y i.1:=rfl
  rw [he,intrinsic_complex_add]
  rfl

theorem concrete_shape_smul (f:Fin 24) (c:ℂ) (x:Selected):
    concreteNativeShape f (c•x)=c•concreteNativeShape f x := by
  funext i
  unfold concreteNativeShape
  have he:intrinsicLocalRods (c•x) i.1=c•intrinsicLocalRods x i.1:=rfl
  rw [he,complexReadout_smul]
  rfl

theorem concrete_local_add (f:Fin 24) (x y:Selected):
    nativeLocalMetric concreteNativeShape f (x+y)=nativeLocalMetric concreteNativeShape f x+nativeLocalMetric concreteNativeShape f y := by
  funext i
  cases i with
  | inl j=>
    change localHeron f (x+y) j=localHeron f x j+localHeron f y j
    simp [localHeron,Matrix.mulVec_add,add_div]
  | inr j=>
    change concreteNativeShape f (x+y) j=(concreteNativeShape f x+concreteNativeShape f y) j
    rw [concrete_shape_add]

theorem concrete_local_smul (f:Fin 24) (c:ℂ) (x:Selected):
    nativeLocalMetric concreteNativeShape f (c•x)=c•nativeLocalMetric concreteNativeShape f x := by
  funext i
  cases i with
  | inl j=>
    change localHeron f (c•x) j=c*localHeron f x j
    simp [localHeron,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  | inr j=>
    change concreteNativeShape f (c•x) j=(c•concreteNativeShape f x) j
    rw [concrete_shape_smul]

/-- Real and imaginary local directions on the actual geometric
metric image assemble to one complex Bloch rod variation. -/
theorem concrete_complex_metric_join (f:Fin 24) (u:LocalVector) (p r:Fin 10→ℝ)
    (hp:realVec (rePart u)=nativeLocalMetric concreteNativeShape f (realVec p))
    (hr:realVec (imPart u)=nativeLocalMetric concreteNativeShape f (realVec r)) :
    u=nativeLocalMetric concreteNativeShape f (realVec p+Complex.I•realVec r) := by
  rw [concrete_local_add,concrete_local_smul,←hp,←hr]
  funext i
  change u i=((u i).re:ℂ)+Complex.I*((u i).im:ℂ)
  rw [mul_comm Complex.I,Complex.re_add_im]

/-- Application of the actual local Schur matrix loss to the literal
concrete native shape map. The real geometric reconstruction is the
only physical model input here; the whole complex reduced kernel is
a consequence of the true real stationary lifts. -/
theorem concrete_local_Schur_kernel {U:Type*}[Fintype U][DecidableEq U]
    (f:Fin 24) (A:Matrix U U ℂ)(P:Matrix U LocalSlot ℂ)(R:Matrix LocalSlot U ℂ)(D:LocalQ)
    (hA:IsUnit A)
    (hS:∀ i j,fromBlocks A P R D i j=fromBlocks A P R D j i)
    (hn:∀x,0≤realLoss (fromBlocks A P R D) x)
    (realMetric:∀ z:U⊕LocalSlot→ℝ,realLoss (fromBlocks A P R D) z=0→
      (∀ i:U,(fromBlocks A P R D*ᵥrealVec z) (.inl i)=0)→
      ∃ p:Fin 10→ℝ,realVec (fun i:LocalSlot=>z (.inr i))=nativeLocalMetric concreteNativeShape f (realVec p)) :
    (∀ u,0≤localLoss (schur A P R D) u) ∧
    (∀ u,localLoss (schur A P R D) u=0→∃ p,u=nativeLocalMetric concreteNativeShape f p) := by
  refine ⟨fun u=>(original_schur_loss_reduction A P R D hA hS hn u).1,?_⟩
  intro u h0
  obtain ⟨hR,hI,r,i⟩:=(original_schur_loss_reduction A P R D hA hS hn u).2 h0
  obtain ⟨p,hp⟩:=realMetric _ hR r
  obtain ⟨q,hq⟩:=realMetric _ hI i
  have hp' : realVec (rePart u)=nativeLocalMetric concreteNativeShape f (realVec p):=hp
  have hq' : realVec (imPart u)=nativeLocalMetric concreteNativeShape f (realVec q):=hq
  exact ⟨_,concrete_complex_metric_join f u p q hp' hq'⟩

#print axioms concrete_local_add
#print axioms concrete_local_smul
#print axioms concrete_local_Schur_kernel
end
end LQG.Continuum.EPRLNativeSewnIncidence
