import LQG.Continuum.EPRLNativeSixRodInverse
import LQG.Continuum.EPRLNativeIntrinsicRodReadout

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeClosureTransport (charge charge_zero)
open LQG.Continuum.EPRLNativeWeightedRows (chargeTerm)
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLOriginalGroupLinearization (nodeCharge)
open LQG.Continuum.EPRLNativeIntrinsicRodReadout
open Matrix Filter
open scoped BigOperators Matrix Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

theorem actual_coherent_flux_incidence (a:Tet) (k:Fin 3) (t:ℝ):
    ∑ b:Tet,coherentFlux V a b k t=charge V a k t := by
  let F:=fun b:Tet=>coherentFlux V a b k t
  have h0:F a=0:=by simp [F,coherentFlux]
  change ∑ b:Tet,F b=_
  rw [←nodeSumNeighbors a F h0]
  unfold charge nodeCharge
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1:e.val.1=a
  · subst a
    simp [F,coherentFlux,e.property]
  · by_cases h2:e.val.2=a
    · subst a
      simp [F,coherentFlux,not_lt_of_gt e.property,e.property,e.property.ne]
    · simp [h1,h2]

theorem actual_sorted_tetra_flux (a:Tet) (k:Fin 3) (t:ℝ):
    ∑ i:Fin 4,coherentFlux V a (tetOpp a i) k t=charge V a k t := by
  have h0:coherentFlux V a a k t=0:=by simp [coherentFlux]
  rw [←actual_coherent_flux_incidence V]
  rw [Fin.sum_univ_succAbove _ a,h0,zero_add]
  simp [tetOpp,tetVertex,oppIndex,Fin.sum_univ_four]
  ring

theorem actual_coherent_tetra_closed (a:Tet) (i:Fin 4):
    ∑ j:Fin 4,coherentGram V a (tetOpp a i) (tetOpp a j) 0=0 := by
  unfold coherentGram
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,actual_sorted_tetra_flux V,charge_zero V,mul_zero]
  simp

theorem cofactorG_det (x y z p q r:ℝ):
    (cofactorG x y z p q r).det=(metricDet x y z p q r)^2 := by
  simp [Matrix.det_fin_three,cofactorG,metricDet]
  ring

/-- Closure fixes face signs up to simultaneous reversal. -/
theorem outward_sign_products (x y z p q r:ℝ) (s:Fin 4→ℝ)
    (hs:∀ i,s i^2=1) (hp:0<metricDet x y z p q r)
    (hcl:∀ i,∑ j:Fin 4,signedAreaGram x y z p q r s i j=0):
    ∀ i j,s i*s j=outwardSign i*outwardSign j := by
  let C:=cofactorG x y z p q r
  let w:Fin 3→ℝ:=fun i=>s i.castSucc+s 3
  have hC (i:Fin 3): s i.castSucc/4*(C*ᵥw) i=0 := by
    have h:=hcl i.castSucc
    convert h using 1
    fin_cases i <;> simp [C,w,signedAreaGram,areaGram,faceBasis,cofactorG,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,Fin.sum_univ_four] <;> ring
  have hz:C*ᵥw=0 := by
    funext i
    have hi:=hs i.castSucc
    have hn:s i.castSucc/4≠0:=by
      apply div_ne_zero _ (by norm_num)
      intro h;rw [h] at hi;norm_num at hi
    exact (mul_eq_zero.mp (hC i)).resolve_left hn
  have hd:C.det≠0:=by dsimp [C];rw [cofactorG_det];positivity
  have hw:w=0:=Matrix.mulVec_injective_of_det_ne_zero hd (hz.trans (Matrix.mulVec_zero _).symm)
  have hs0:(s 0)=-s 3:=by have h:=congrFun hw 0;change s 0+s 3=0 at h;linarith
  have hs1:(s 1)=-s 3:=by have h:=congrFun hw 1;change s 1+s 3=0 at h;linarith
  have hs2:(s 2)=-s 3:=by have h:=congrFun hw 2;change s 2+s 3=0 at h;linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hs0,hs1,hs2,outwardSign,←pow_two,hs]

theorem innerSix_trueRodSquared (x y z p q r:ℝ):
    innerSix (fun k=>trueRodSquared x y z p q r k)=![x,y,z,p,q,r] := by
  funext i;fin_cases i <;> simp [innerSix,trueRodSquared] <;> ring

/-- Exact same concrete common intrinsic rod chart used by the
sewn 350-dimensional pencil, not a merely equivalent local chart. -/
theorem actual_rod_innerSix (dX:Fin 5→Vec) (a:Tet) (t:ℝ):
    innerSix (fun k=>actualTetRod f dX a k t)=tetMetric f dX a t := by
  have hR (k:Fin 6):actualTetRod f dX a k t=trueRodSquared
    (tetMetric f dX a t 0) (tetMetric f dX a t 1) (tetMetric f dX a t 2)
    (tetMetric f dX a t 3) (tetMetric f dX a t 4) (tetMetric f dX a t 5) k :=
      (trueRodSquared_actual f dX a k t).symm
  have he:(fun k=>actualTetRod f dX a k t)=fun k=>trueRodSquared
    (tetMetric f dX a t 0) (tetMetric f dX a t 1) (tetMetric f dX a t 2)
    (tetMetric f dX a t 3) (tetMetric f dX a t 4) (tetMetric f dX a t 5) k := funext hR
  rw [he,innerSix_trueRodSquared]
  funext k;fin_cases k <;> rfl

theorem actual_intrinsic_gram_same_chart (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b))
    (hGram:∀ a b d,SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d))
    (a:Tet) :
    ∀ i j,SameJet (fun t=>coherentGram V a (tetOpp a i) (tetOpp a j) t)
      (fun t=>gramOfRods (fun k=>actualTetRod f dX a k t) i j) := by
  have hc:=actual_common_calibration V c dX D hInv hArea
  obtain ⟨s,hs,hG⟩:=actual_tet_metric_gram_jet f hf c dX D hInv hc a
  have hJ (i j:Fin 4):SameJet (fun t=>coherentGram V a (tetOpp a i) (tetOpp a j) t)
      (fun t=>tetMixedGram f dX a s t i j) :=
    (hGram a (tetOpp a i) (tetOpp a j)).symm.trans (hG i j)
  let g:=tetMetric f dX a 0
  have hp:0<metricDet (g 0) (g 1) (g 2) (g 3) (g 4) (g 5):=native_tet_metric_pos f hf dX a
  have hcl (i:Fin 4): ∑ j:Fin 4,signedAreaGram (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) s i j=0 := by
    change ∑ j:Fin 4,tetMixedGram f dX a s 0 i j=0
    calc
      _ = ∑ j:Fin 4,coherentGram V a (tetOpp a i) (tetOpp a j) 0 :=
        Finset.sum_congr rfl (fun j _=>(hJ i j).1.symm)
      _=0:=actual_coherent_tetra_closed V a i
  have hsMul:=outward_sign_products (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) s hs hp hcl
  intro i j
  have he:(fun t=>tetMixedGram f dX a s t i j)=(fun t=>gramOfRods (fun k=>actualTetRod f dX a k t) i j) := by
    funext t
    unfold tetMixedGram gramOfRods
    rw [actual_rod_innerSix]
    unfold signedAreaGram
    rw [hsMul i j]
  rw [←he]
  exact hJ i j

#print axioms actual_coherent_tetra_closed
#print axioms actual_intrinsic_gram_same_chart
end
end LQG.Continuum.EPRLNativeFluxGramReadout
