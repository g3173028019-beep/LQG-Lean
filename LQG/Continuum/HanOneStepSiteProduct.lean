import LQG.Continuum.HanSevenHalfProduct
/-! Product rearrangement over all sites, keeping identical but independent
past/future frame measures, without any identification of samples. -/
noncomputable section
open MeasureTheory
namespace LQG.Continuum.HanReflect
variable {X:Type*}[MeasurableSpace X]
theorem seven_all_sites (S:Type*)[Fintype S](μ:Measure X)[SigmaFinite μ]:
 MeasurePreserving (fun z:(S→Fin 5→X)×((S→X)×(S→X))=>fun a=>sevenEquiv X (z.1 a,(z.2.1 a,z.2.2 a)))
 ((Measure.pi (fun _:S=>Measure.pi (fun _:Fin 5=>μ))).prod ((Measure.pi (fun _:S=>μ)).prod (Measure.pi (fun _:S=>μ))))
 (Measure.pi (fun _:S=>Measure.pi (fun _:Fin 7=>μ))):=by
  let f:=(Measure.pi (fun _:Fin 5=>μ))
  have P:MeasurePreserving (fun z:(S→X)×(S→X)=>fun a=>(z.1 a,z.2 a))
    ((Measure.pi (fun _:S=>μ)).prod (Measure.pi (fun _:S=>μ))) (Measure.pi (fun _:S=>μ.prod μ)):=
    (measurePreserving_arrowProdEquivProdArrow X X S (fun _=>μ) (fun _=>μ)).symm
  have Q:MeasurePreserving (fun z:(S→Fin 5→X)×(S→X×X)=>fun a=>(z.1 a,z.2 a))
    ((Measure.pi (fun _:S=>f)).prod (Measure.pi (fun _:S=>μ.prod μ))) (Measure.pi (fun _:S=>f.prod (μ.prod μ))):=
    (measurePreserving_arrowProdEquivProdArrow (Fin 5→X) (X×X) S (fun _=>f) (fun _=>μ.prod μ)).symm
  have P1:MeasurePreserving (Prod.map id (fun z:(S→X)×(S→X)=>fun a=>(z.1 a,z.2 a))) _ _:=(MeasurePreserving.id (Measure.pi (fun _:S=>f))).prod P
  have Z:=measurePreserving_pi (fun _:S=>f.prod (μ.prod μ)) (fun _:S=>Measure.pi (fun _:Fin 7=>μ)) (fun _=>seven_product μ)
  exact Z.comp (Q.comp P1)
#print axioms seven_all_sites
end LQG.Continuum.HanReflect
