import LQG.Continuum.EPRLNativeFluxGramReadout
import LQG.Continuum.EPRLNativeWeightedRows
import LQG.Continuum.EPRLNativeMixedGroup

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeRestConormal
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeWeightedRows
open LQG.Continuum.EPRLNativeMixedGroup
open Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 600000

/-- Real first jets are compared at the physical reference, not as
identities on a falsely assumed nearby exact stationary branch. -/
def SameJet (F G:ℝ→ℝ) : Prop :=
  F 0=G 0 ∧ HasDerivAt (fun t=>F t-G t) 0 0 ∧ DifferentiableAt ℝ G 0

theorem SameJet.first {F G:ℝ→ℝ} (h:SameJet F G):
    HasDerivAt F (deriv G 0) 0 := by
  have H:=h.2.1.fun_add h.2.2.hasDerivAt
  simpa using H

theorem same_jet_of_deriv {F G:ℝ→ℝ} {x:ℝ}
    (h:F 0=G 0) (hF:HasDerivAt F x 0) (hG:HasDerivAt G x 0) : SameJet F G :=
  ⟨h,by simpa using hF.fun_sub hG,hG.differentiableAt⟩

theorem SameJet.symm {F G:ℝ→ℝ} (h:SameJet F G) : SameJet G F :=
  same_jet_of_deriv h.1.symm h.2.2.hasDerivAt h.first

theorem SameJet.trans {F G H:ℝ→ℝ} (h:SameJet F G) (h':SameJet G H) :
    SameJet F H := by
  refine same_jet_of_deriv (h.1.trans h'.1) ?_ h'.2.2.hasDerivAt
  exact h.first.congr_deriv h'.first.deriv

theorem SameJet.mul {F G H K:ℝ→ℝ} (h:SameJet F G) (h':SameJet H K):
    SameJet (fun t=>F t*H t) (fun t=>G t*K t) := by
  refine same_jet_of_deriv (by rw [h.1,h'.1]) ?_ (h.2.2.hasDerivAt.fun_mul h'.2.2.hasDerivAt)
  simpa only [h.1,h'.1] using h.first.fun_mul h'.first

theorem SameJet.const_mul {F G:ℝ→ℝ} (h:SameJet F G) (c:ℝ):
    SameJet (fun t=>c*F t) (fun t=>c*G t) :=
  same_jet_of_deriv (by rw [h.1]) (h.first.const_mul _) (h.2.2.hasDerivAt.const_mul _)

theorem SameJet.sum {ι:Type*} (s:Finset ι) (F G:ι→ℝ→ℝ)
    (h:∀ i∈s,SameJet (F i) (G i)):
    SameJet (fun t=>∑ i∈s,F i t) (fun t=>∑ i∈s,G i t) :=
  same_jet_of_deriv (Finset.sum_congr rfl (fun i hi=>(h i hi).1))
    (HasDerivAt.fun_sum (fun i hi=>(h i hi).first))
    (HasDerivAt.fun_sum (fun i hi=>(h i hi).2.2.hasDerivAt))

theorem SameJet.div {F G H K:ℝ→ℝ} (h:SameJet F G) (h':SameJet H K)
    (hn:K 0≠0) : SameJet (fun t=>F t/H t) (fun t=>G t/K t) := by
  refine same_jet_of_deriv (by rw [h.1,h'.1]) ?_ (h.2.2.hasDerivAt.fun_div h'.2.2.hasDerivAt hn)
  simpa only [h.1,h'.1] using h.first.fun_div h'.first (h'.1.trans_ne hn)

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
  (V:VertexVariation R)

def restFlux (J:FaceSinhJet V) (a b:Tet) (k:Fin 3) (t:ℝ):ℝ :=
  W (f:=f) a*pairCoeff V J a b t*restAxis (V.frames a t) k (covMatrix (normalCurve V b t))

def coherentFlux (a b:Tet) (k:Fin 3) (t:ℝ):ℝ :=
  if h:a<b then V.spin ⟨(a,b),h⟩ t*boundaryAxis k (V.front ⟨(a,b),h⟩ t)
  else if h:b<a then V.spin ⟨(b,a),h⟩ t*boundaryAxis k (V.back ⟨(b,a),h⟩ t)
  else 0

theorem chargeTerm_differentiable (a:Tet) (k:Fin 3) (e:Face):
    DifferentiableAt ℝ (chargeTerm V a k e) 0 := by
  unfold chargeTerm
  have hj := (V.spinSmooth e).differentiableAt (by norm_num)
  by_cases h:e.val.1=a
  · simp only [if_pos h]
    exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0
      ((V.frontSmooth e).differentiableAt (by norm_num)))
  · by_cases h':e.val.2=a
    · simp only [if_neg h,if_pos h']
      exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0
        ((V.backSmooth e).differentiableAt (by norm_num)))
    · simp only [if_neg h,if_neg h',mul_zero]
      exact differentiableAt_const _

theorem actual_restFlux_jet (J:FaceSinhJet V) (a b:Tet) (k:Fin 3):
    SameJet (restFlux V J a b k) (coherentFlux V a b k) := by
  by_cases h:a=b
  · subst b
    have h1:restFlux V J a a k=fun _:ℝ=>0:=by
      funext t; simp [restFlux,pairCoeff_self]
    have h2:coherentFlux V a a k=fun _:ℝ=>0:=by
      funext t;simp [coherentFlux]
    rw [h1,h2]
    exact same_jet_of_deriv rfl (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  · obtain hab|hba:=lt_or_gt_of_ne h
    · let e:Face:=⟨(a,b),hab⟩
      have hG:coherentFlux V a b k=chargeTerm V a k e:=by
        funext t;simp [coherentFlux,chargeTerm,e,hab]
      have hF:restFlux V J a b k=fun t=>W (f:=f) a*faceWeighted V J a k e t:=by
        funext t
        have hE:pairCoeff V J a b t=faceCoeff V J e t:=pairCoeff_face V J e t
        simp only [restFlux,hE,faceWeighted,e,if_true,normalCurve_matrix,map_smul,smul_eq_mul]
        ring
      have H:=faceWeighted_error_jet V J a k e
      have he:(fun t=>W (f:=f) a*(faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a))=
          fun t=>restFlux V J a b k t-coherentFlux V a b k t := by
        funext t
        rw [hF,hG]
        field_simp [W_ne (hf:=hf) a]
      refine ⟨?_,?_,?_⟩
      · have hh:=congrFun he 0
        rw [H.1,mul_zero] at hh
        exact sub_eq_zero.mp hh.symm
      · have hh:=H.2.const_mul (W (f:=f) a)
        rwa [he,mul_zero] at hh
      · rw [hG]
        exact chargeTerm_differentiable V a k e
    · let e:Face:=⟨(b,a),hba⟩
      have hG:coherentFlux V a b k=chargeTerm V a k e:=by
        funext t;simp [coherentFlux,chargeTerm,e,hba,not_lt_of_gt hba,hba.ne]
      have hF:restFlux V J a b k=fun t=>W (f:=f) a*faceWeighted V J a k e t:=by
        funext t
        have hE:pairCoeff V J a b t=faceCoeff V J e t:=
          (pairCoeff_symm V J a b t).trans (pairCoeff_face V J e t)
        simp only [restFlux,hE,faceWeighted,e,if_neg hba.ne,if_true,
          normalCurve_matrix,map_smul,smul_eq_mul]
        ring
      have H:=faceWeighted_error_jet V J a k e
      have he:(fun t=>W (f:=f) a*(faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a))=
          fun t=>restFlux V J a b k t-coherentFlux V a b k t := by
        funext t
        rw [hF,hG]
        field_simp [W_ne (hf:=hf) a]
      refine ⟨?_,?_,?_⟩
      · have hh:=congrFun he 0
        rw [H.1,mul_zero] at hh
        exact sub_eq_zero.mp hh.symm
      · have hh:=H.2.const_mul (W (f:=f) a)
        rwa [he,mul_zero] at hh
      · rw [hG]
        exact chargeTerm_differentiable V a k e

def nativeBivForm (J:FaceSinhJet V) (a b:Tet) (t:ℝ) (i j:Fin 4):ℝ :=
  pairCoeff V J a b t*wedgeEntry (normalCurve V a t) (normalCurve V b t) i j

def coherentGram (a b c:Tet) (t:ℝ):ℝ :=
  ∑ k:Fin 3,coherentFlux V a b k t*coherentFlux V a c k t

theorem native_bivForm_gram (J:FaceSinhJet V) (a b c:Tet) (t:ℝ):
    bivGram (nativeBivForm V J a b t) (nativeBivForm V J a c t)=
      ∑ k:Fin 3,restFlux V J a b k t*restFlux V J a c k t := by
  unfold nativeBivForm
  rw [normalWedge_rest_gram]
  simp [restFlux,Fin.sum_univ_three]
  ring

/-- Physical matched bivectors give exactly the first jets of the
four spin areas and their normalized coherent angular readout,
through the native Lorentzian rest-frame Gram. -/
theorem actual_coherent_gram_jet (J:FaceSinhJet V) (a b c:Tet):
    SameJet (fun t=>bivGram (nativeBivForm V J a b t) (nativeBivForm V J a c t))
      (coherentGram V a b c) := by
  simp only [native_bivForm_gram,coherentGram]
  exact SameJet.sum Finset.univ _ _ fun k _=>
    (actual_restFlux_jet V J a b k).mul (actual_restFlux_jet V J a c k)

theorem actual_coherent_area_jet_left (J:FaceSinhJet V) (e:Face):
    SameJet (fun t=>bivGram (nativeBivForm V J e.val.1 e.val.2 t)
      (nativeBivForm V J e.val.1 e.val.2 t)) (fun t=>(V.spin e t)^2) := by
  have h:=actual_coherent_gram_jet V J e.val.1 e.val.2 e.val.2
  have hEq:coherentGram V e.val.1 e.val.2 e.val.2=ᶠ[𝓝 0](fun t=>(V.spin e t)^2) := by
    filter_upwards [V.unitFront e] with t ht
    have h0:=pauli_coordinate_norm (V.front e t)
    rw [ht] at h0
    simp only [coherentGram,coherentFlux,dif_pos e.property,Fin.sum_univ_three]
    nlinarith [show V.spin e t^2*((boundaryAxis 0 (V.front e t))^2+
      (boundaryAxis 1 (V.front e t))^2+(boundaryAxis 2 (V.front e t))^2)=V.spin e t^2 by rw [h0];ring]
  refine ⟨h.1.trans hEq.self_of_nhds,?_,?_⟩
  · have he : (fun t=>bivGram (nativeBivForm V J e.val.1 e.val.2 t)
        (nativeBivForm V J e.val.1 e.val.2 t)-(V.spin e t)^2) =ᶠ[𝓝 0]
        (fun t=>bivGram (nativeBivForm V J e.val.1 e.val.2 t)
        (nativeBivForm V J e.val.1 e.val.2 t)-coherentGram V e.val.1 e.val.2 e.val.2 t) :=
      hEq.mono (fun t ht=>by dsimp only; rw [ht])
    exact h.2.1.congr_of_eventuallyEq he
  · exact ((V.spinSmooth e).differentiableAt (by norm_num)).pow 2

/-- The Gram bilinear readout is transported by componentwise actual
bivector jets. This is applied to the previously reconstructed native
determinant-weighted affine edge and inverse-conormal variations. -/
theorem bivGram_jet {F G H K:ℝ→Fin 4→Fin 4→ℝ}
    (h:∀ i j,SameJet (fun t=>F t i j) (fun t=>G t i j))
    (h':∀ i j,SameJet (fun t=>H t i j) (fun t=>K t i j)):
    SameJet (fun t=>bivGram (F t) (H t)) (fun t=>bivGram (G t) (K t)) := by
  have HJ:=SameJet.const_mul (SameJet.sum Finset.univ _ _ (fun i (_:i∈Finset.univ)=> 
    SameJet.sum Finset.univ _ _ (fun j (_:j∈Finset.univ)=>
      ((h i j).mul (h' i j)).const_mul (covWeight i*covWeight j)))) (-1/2)
  convert HJ using 1 <;> funext t <;> unfold bivGram <;> ring_nf

#print axioms actual_restFlux_jet
#print axioms actual_coherent_gram_jet
#print axioms actual_coherent_area_jet_left
#print axioms bivGram_jet
end
end LQG.Continuum.EPRLNativeFluxGramReadout
