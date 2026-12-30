import LQG.Continuum.EPRLNativeFluxGramJet
import LQG.Continuum.EPRLNativeGeometricFirstJet

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeWeightedRows
open LQG.Continuum.EPRLNativeGeometricFirstJet
open LQG.Continuum.EPRLNativeClosureTransport (charge)
open LQG.Continuum.EPRLNativeMixedGroup
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 450000

theorem SameJet.sqrt {F G:ℝ→ℝ} (h:SameJet F G) (hp:0<G 0):
    SameJet (fun t=>Real.sqrt (F t)) (fun t=>Real.sqrt (G t)) := by
  refine same_jet_of_deriv (by rw [h.1]) ?_ (h.2.2.hasDerivAt.sqrt hp.ne')
  simpa only [h.1] using h.first.sqrt (h.1.trans_ne hp.ne')

theorem SameJet.congr_right {F G H:ℝ→ℝ} (h:SameJet F G) (he:G=ᶠ[𝓝 0]H):
    SameJet F H := by
  refine same_jet_of_deriv (h.1.trans he.self_of_nhds) h.first ?_
  exact h.2.2.hasDerivAt.congr_of_eventuallyEq he.symm

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
  (V:VertexVariation R)

def geomForm (c:ℝ) (dX D:Fin 5→Vec) (a b:Tet) (t:ℝ) (l m:Fin 4):ℝ :=
  geometricScale f c dX t*wedgeEntry (affineNormal f D a t) (affineNormal f D b t) l m

theorem geomForm_swap (c:ℝ) (dX D:Fin 5→Vec) (a b:Tet) (t:ℝ) (l m:Fin 4):
    geomForm (f:=f) c dX D b a t l m= -geomForm (f:=f) c dX D a b t l m := by
  unfold geomForm wedgeEntry
  ring

theorem nativeBivForm_swap (J:FaceSinhJet V) (a b:Tet) (t:ℝ) (l m:Fin 4):
    nativeBivForm V J b a t l m= -nativeBivForm V J a b t l m := by
  unfold nativeBivForm wedgeEntry
  rw [pairCoeff_symm V J b a t]
  ring

def geomGram (c:ℝ) (dX D:Fin 5→Vec) (a b d:Tet) (t:ℝ):ℝ :=
  bivGram (geomForm (f:=f) c dX D a b t) (geomForm (f:=f) c dX D a d t)

def geomArea (c:ℝ) (dX D:Fin 5→Vec) (a b:Tet) (t:ℝ):ℝ :=
  Real.sqrt (geomGram (f:=f) c dX D a b b t)

def geomShape (c:ℝ) (dX D:Fin 5→Vec) (a b d:Tet) (t:ℝ):ℝ :=
  geomGram (f:=f) c dX D a b d t/(geomArea (f:=f) c dX D a b t*geomArea (f:=f) c dX D a d t)

def faceSpin (a b:Tet) (t:ℝ):ℝ :=
  if h:a<b then V.spin ⟨(a,b),h⟩ t
  else if h:b<a then V.spin ⟨(b,a),h⟩ t else 0

def coherentAxis (a b:Tet) (k:Fin 3) (t:ℝ):ℝ :=
  if h:a<b then boundaryAxis k (V.front ⟨(a,b),h⟩ t)
  else if h:b<a then boundaryAxis k (V.back ⟨(b,a),h⟩ t) else 0

def coherentShape (a b d:Tet) (t:ℝ):ℝ :=
  ∑ k:Fin 3,coherentAxis V a b k t*coherentAxis V a d k t

theorem faceSpin_positive (a b:Tet) (h:a≠b):0<faceSpin V a b 0 := by
  obtain hab|hba:=lt_or_gt_of_ne h
  · simpa [faceSpin,hab] using V.spin_positive ⟨(a,b),hab⟩
  · simpa [faceSpin,hba,not_lt_of_gt hba] using V.spin_positive ⟨(b,a),hba⟩

theorem faceSpin_diff (a b:Tet):DifferentiableAt ℝ (faceSpin V a b) 0 := by
  unfold faceSpin
  by_cases hab:a<b
  · simp only [dif_pos hab]
    exact (V.spinSmooth _).differentiableAt (by norm_num)
  · by_cases hba:b<a
    · simp only [dif_neg hab,dif_pos hba]
      exact (V.spinSmooth _).differentiableAt (by norm_num)
    · simp only [dif_neg hab,dif_neg hba]
      exact differentiableAt_const _

theorem coherentFlux_axis (a b:Tet) (k:Fin 3) (t:ℝ):
    coherentFlux V a b k t=faceSpin V a b t*coherentAxis V a b k t := by
  by_cases h:a<b
  · simp [coherentFlux,faceSpin,coherentAxis,h]
  · by_cases hr:b<a <;> simp [coherentFlux,faceSpin,coherentAxis,h,hr]

theorem coherentGram_shape (a b d:Tet) (t:ℝ):
    coherentGram V a b d t=(faceSpin V a b t*faceSpin V a d t)*coherentShape V a b d t := by
  simp only [coherentGram,coherentShape,coherentFlux_axis,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coherentAxis_unit (a b:Tet) (h:a≠b):
    ∀ᶠ t in 𝓝 0,coherentShape V a b b t=1 := by
  obtain hab|hba:=lt_or_gt_of_ne h
  · let e:Face:=⟨(a,b),hab⟩
    filter_upwards [V.unitFront e] with t ht
    have hN:=pauli_coordinate_norm (V.front e t)
    rw [ht,one_pow] at hN
    simpa [coherentShape,coherentAxis,hab,Fin.sum_univ_three,pow_two,e] using hN
  · let e:Face:=⟨(b,a),hba⟩
    filter_upwards [V.unitBack e] with t ht
    have hN:=pauli_coordinate_norm (V.back e t)
    rw [ht,one_pow] at hN
    simpa [coherentShape,coherentAxis,hba,not_lt_of_gt hba,Fin.sum_univ_three,pow_two,e] using hN

/-- All physical matched conormal wedges reconstruct the actual
metric area and angular Gram readouts at a native vertex. The same
single genuine vertex motion dX and inverse-normal first jet D works
on all ten areas and every shared tetrahedron's full shape Gram. -/
theorem physical_geometric_readout_jets (J:FaceSinhJet V)
    (closure:∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0):
    ∃ c:ℝ,c≠0 ∧ ∃ dX D:Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      (∀ a b d,SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d)) ∧
      (∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b)) ∧
      (∀ a b d,a≠b→a≠d→SameJet (geomShape (f:=f) c dX D a b d) (coherentShape V a b d)) := by
  obtain ⟨c,hc,dX,D,hInv,hGeom⟩:=physical_weighted_form_is_geometric V J closure
  have hPositive (a b:Tet) (hab:a<b) (l m:Fin 4) :
      SameJet (fun t=>geomForm (f:=f) c dX D a b t l m)
        (fun t=>nativeBivForm V J a b t l m) := by
    let e:Face:=⟨(a,b),hab⟩
    obtain ⟨h0,v,hA,hB⟩:=hGeom e l m
    have hEq:actualForm V J e l m=fun t=>nativeBivForm V J a b t l m := by
      funext t
      unfold actualForm nativeBivForm
      rw [show pairCoeff V J a b t=faceCoeff V J e t from pairCoeff_face V J e t]
    rw [hEq] at h0 hA
    exact same_jet_of_deriv h0.symm hB hA
  have hForm (a b:Tet) (l m:Fin 4):
      SameJet (fun t=>geomForm (f:=f) c dX D a b t l m)
        (fun t=>nativeBivForm V J a b t l m) := by
    rcases lt_trichotomy a b with hab|hab|hba
    · exact hPositive a b hab l m
    · subst b
      have h1:(fun t=>geomForm (f:=f) c dX D a a t l m)=fun _:ℝ=>0:=by
        funext t; simp [geomForm,wedgeEntry,mul_comm]
      have h2:(fun t=>nativeBivForm V J a a t l m)=fun _:ℝ=>0:=by
        funext t; simp [nativeBivForm,pairCoeff_self]
      rw [h1,h2]
      exact same_jet_of_deriv rfl (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    · have hJ:=(hPositive b a hba l m).const_mul (-1)
      have h1 : (fun t=> -1*geomForm (f:=f) c dX D b a t l m)=
          fun t=>geomForm (f:=f) c dX D a b t l m := by
        funext t; rw [geomForm_swap c dX D a b t l m];ring
      have h2 : (fun t=> -1*nativeBivForm V J b a t l m)=
          fun t=>nativeBivForm V J a b t l m := by
        funext t;rw [nativeBivForm_swap V J a b t l m];ring
      rw [h1,h2] at hJ
      exact hJ
  have hGram (a b d:Tet):SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d) :=
    (bivGram_jet (hForm a b) (hForm a d)).trans (actual_coherent_gram_jet V J a b d)
  have hA (a b:Tet) (h:a≠b):SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b) := by
    have he:coherentGram V a b b=ᶠ[𝓝 0](fun t=>faceSpin V a b t^2) := by
      filter_upwards [coherentAxis_unit V a b h] with t ht
      rw [coherentGram_shape,ht,mul_one,pow_two]
    have hSq := (hGram a b b).congr_right he
    have hPos:=faceSpin_positive V a b h
    have hS := hSq.sqrt (sq_pos_of_pos hPos)
    apply hS.congr_right
    filter_upwards [(faceSpin_diff V a b).continuousAt.eventually (lt_mem_nhds hPos)] with t ht
    exact Real.sqrt_sq ht.le
  refine ⟨c,hc,dX,D,hInv,hGram,hA,?_⟩
  intro a b d hb hd
  have hpos:faceSpin V a b 0*faceSpin V a d 0≠0 :=
    mul_ne_zero (faceSpin_positive V a b hb).ne' (faceSpin_positive V a d hd).ne'
  have hJ := (hGram a b d).div ((hA a b hb).mul (hA a d hd)) hpos
  apply hJ.congr_right
  filter_upwards [(faceSpin_diff V a b).continuousAt.eventually_ne (faceSpin_positive V a b hb).ne',
    (faceSpin_diff V a d).continuousAt.eventually_ne (faceSpin_positive V a d hd).ne'] with t hbt hdt
  rw [coherentGram_shape]
  exact mul_div_cancel_left₀ _ (mul_ne_zero hbt hdt)

#print axioms physical_geometric_readout_jets
end
end LQG.Continuum.EPRLNativeFluxGramReadout
