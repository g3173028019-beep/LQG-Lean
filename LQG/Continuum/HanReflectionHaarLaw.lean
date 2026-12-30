import LQG.Continuum.HanSpatialReflection
/-! Exact product Haar time slicing with the actual permutation of the
seven independent, unbounded Lorentz variables at each reflected site.
No invariance of a noncompact integral under an ad hoc finite shift is assumed. -/
noncomputable section
open MeasureTheory Finset
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
def stations (S:Type*):S⊕S≃pairV S where
 toFun:=Sum.elim (fun s=>(s,0)) (fun s=>(s,1))
 invFun:=fun p=>if p.2=0 then .inl p.1 else .inr p.1
 left_inv:=by rintro (x|x) <;> simp
 right_inv:=by rintro ⟨x,t⟩;fin_cases t <;>rfl
def slicingEquiv (S:Type*)[Fintype S]:Layer S×Layer S ≃ᵐ CubeStar.Field (pairV S):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:S⊕S=>CubeStar.Config)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:pairV S=>CubeStar.Config) (stations S))
theorem unreflected_pair (p:Layer S×Layer S):slicingEquiv S p=pairField p.1 p.2:=by
  funext s;obtain ⟨a,t⟩:=s;fin_cases t <;>rfl
theorem slice_law:MeasurePreserving (slicingEquiv S) ((siteMeasure S).prod (siteMeasure S)) (siteMeasure (pairV S)):=by
  exact (measurePreserving_piCongrLeft (fun _:pairV S=>starHaar) (stations S)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _:S⊕S=>starHaar))
theorem perm_law:MeasurePreserving (fun x:CubeStar.Config=>fun i=>x (revSlot i)) starHaar starHaar:=by
  have P:=measurePreserving_piCongrLeft (fun _:Fin 7=>haarC) revSlot
  have e:(fun x:CubeStar.Config=>fun i=>x (revSlot i))=(MeasurableEquiv.piCongrLeft (fun _:Fin 7=>LQG.SpinFoam.Frame) revSlot):=by
    funext x i;fin_cases i <;>rfl
  rw [e];exact P
theorem mirror_law:MeasurePreserving (mirror (S:=S)) (siteMeasure S) (siteMeasure S):=
 measurePreserving_pi (fun _:S=>starHaar) (fun _:S=>starHaar) (fun _=>perm_law)
def assemble (p:Layer S×Layer S):CubeStar.Field (pairV S):=pairField p.1 (mirror p.2)
theorem assemble_law:MeasurePreserving (assemble (S:=S)) ((siteMeasure S).prod (siteMeasure S)) (siteMeasure (pairV S)):=by
  letI : SigmaFinite (siteMeasure S):=by unfold siteMeasure;infer_instance
  let b:Layer S×Layer S→Layer S×Layer S:=fun q=>(q.1,mirror q.2)
  have e:assemble (S:=S)=slicingEquiv S ∘ b:=by funext q;exact (unreflected_pair (b q)).symm
  rw [e];exact slice_law.comp ((MeasurePreserving.id (siteMeasure S)).prod mirror_law)
#print axioms slice_law
#print axioms assemble_law
end LQG.Continuum.HanReflect
