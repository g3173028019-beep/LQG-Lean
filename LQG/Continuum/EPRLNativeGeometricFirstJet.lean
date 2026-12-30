import LQG.Continuum.EPRLNativeWeightedRows

namespace LQG.Continuum.EPRLNativeGeometricFirstJet
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeWeightedRows
open LQG.Continuum.EPRLNativeClosureTransport (charge)
open scoped Topology BigOperators
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def actualForm (J:FaceSinhJet V) (e:Face) (l m:Fin 4) (t:ℝ):ℝ:=
  faceCoeff V J e t*wedgeEntry (normalCurve V e.val.1 t) (normalCurve V e.val.2 t) l m

theorem physical_face_form_jet (J:FaceSinhJet V) (c:ℝ)
    (dN:Tet→Vec) (dS:Tet→Tet→ℝ)
    (nJet:∀ a l,HasDerivAt (fun t=>normalCurve V a t l) (dN a l) 0)
    (sJet:∀ a b,HasDerivAt (fullCoeff V J c a b) (dS a b) 0)
    (s0:∀ a b,fullCoeff V J c a b 0=c)
    (e:Face) (l m:Fin 4):
    actualForm V J e l m 0=c*wedgeEntry (covector f e.val.1) (covector f e.val.2) l m ∧
    HasDerivAt (actualForm V J e l m)
      (dS e.val.1 e.val.2*wedgeEntry (covector f e.val.1) (covector f e.val.2) l m+
        c*wedgeJet f dN e.val.1 e.val.2 l m) 0 := by
  have hEq:fullCoeff V J c e.val.1 e.val.2=faceCoeff V J e := by
    funext t
    rw [fullCoeff,if_neg e.property.ne,pairCoeff_face]
  have hs:faceCoeff V J e 0=c:=by rw [←hEq,s0]
  have hSD:=sJet e.val.1 e.val.2
  rw [hEq] at hSD
  have hW := ((nJet e.val.1 l).fun_mul (nJet e.val.2 m)).fun_sub
    ((nJet e.val.1 m).fun_mul (nJet e.val.2 l))
  have hWW:HasDerivAt (fun t=>wedgeEntry (normalCurve V e.val.1 t) (normalCurve V e.val.2 t) l m)
      (wedgeJet f dN e.val.1 e.val.2 l m) 0 := by
    convert hW using 1 <;> simp [wedgeEntry,wedgeJet,normalCurve_zero] <;> ring
  refine ⟨by simp [actualForm,hs,normalCurve_zero],?_⟩
  have hD:=hSD.fun_mul hWW
  change HasDerivAt (fun t=>faceCoeff V J e t*wedgeEntry (normalCurve V e.val.1 t) (normalCurve V e.val.2 t) l m) _ 0
  simpa [hs,normalCurve_zero] using hD

/-- Given the literal original relative Gram first-jet equations
and the actual original body closure derivative, recover the actual
geometric vertex motion whose determinant-normal wedge has EXACTLY
the same first jet as the physical spin-foam weighted bivector form.
All shared original physical area and normal inputs appear in
actualForm, not in a free prescribed tangent. -/
theorem physical_weighted_form_is_geometric_with_coeff (J:FaceSinhJet V)
    (closure:∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0):
    ∃ c:ℝ,c≠0 ∧ (∀ e:Face,faceCoeff V J e 0=c) ∧ ∃ dX D:Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      ∀ e:Face,∀ l m:Fin 4,
        actualForm V J e l m 0=
          geometricScale f c dX 0*wedgeEntry (affineNormal f D e.val.1 0) (affineNormal f D e.val.2 0) l m ∧
        ∃ v:ℝ,HasDerivAt (actualForm V J e l m) v 0 ∧
          HasDerivAt (fun t=>geometricScale f c dX t*
            wedgeEntry (affineNormal f D e.val.1 t) (affineNormal f D e.val.2 t) l m) v 0 := by
  obtain ⟨c,hc,dN,dS,hn,hs,hs0,hsym,hclosed⟩:=physical_weighted_conormal_rows V J closure
  obtain ⟨dX,D,hInv,hGeo⟩:=native_conormal_geometric_first_jet f hf c hc dN dS hsym hclosed
  have hBase (e:Face): faceCoeff V J e 0=c:=by
    have hh:=hs0 e.val.1 e.val.2
    rwa [fullCoeff,if_neg e.property.ne,pairCoeff_face] at hh
  refine ⟨c,hc,hBase,dX,D,hInv,?_⟩
  intro e l m
  obtain ⟨h0,hD⟩:=physical_face_form_jet V J c dN dS hn hs hs0 e l m
  refine ⟨?_,_,hD,hGeo e.val.1 e.val.2 e.property.ne l m⟩
  have hN0 (i:Tet):affineNormal f D i 0=covector f i:=by funext l;simp [affineNormal]
  rw [geometricScale_zero f hf,hN0,hN0]
  exact h0

theorem physical_weighted_form_is_geometric (J:FaceSinhJet V)
    (closure:∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0):
    ∃ c:ℝ,c≠0 ∧ ∃ dX D:Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      ∀ e:Face,∀ l m:Fin 4,
        actualForm V J e l m 0=
          geometricScale f c dX 0*wedgeEntry (affineNormal f D e.val.1 0) (affineNormal f D e.val.2 0) l m ∧
        ∃ v:ℝ,HasDerivAt (actualForm V J e l m) v 0 ∧
          HasDerivAt (fun t=>geometricScale f c dX t*
            wedgeEntry (affineNormal f D e.val.1 t) (affineNormal f D e.val.2 t) l m) v 0 := by
  obtain ⟨c,hc,_,dX,D,hInv,hW⟩:=physical_weighted_form_is_geometric_with_coeff V J closure
  exact ⟨c,hc,dX,D,hInv,hW⟩

#print axioms physical_face_form_jet
#print axioms physical_weighted_form_is_geometric_with_coeff
#print axioms physical_weighted_form_is_geometric
end
end LQG.Continuum.EPRLNativeGeometricFirstJet
