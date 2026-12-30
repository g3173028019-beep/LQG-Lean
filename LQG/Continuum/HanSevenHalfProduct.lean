import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin
/-! Local product of five spatial and two temporal independent Haar
slots, before choosing the noncompact frame group. -/
noncomputable section
open MeasureTheory Matrix
namespace LQG.Continuum.HanReflect
variable {X:Type*}[MeasurableSpace X]
def sevenEquiv (X:Type*)[MeasurableSpace X]:((Fin 5→X)×(X×X))≃ᵐ(Fin 7→X):=
 ((MeasurableEquiv.refl (Fin 5→X)).prodCongr (MeasurableEquiv.piFinTwo (fun _:Fin 2=>X)).symm).trans
 ((MeasurableEquiv.sumPiEquivProdPi (fun _:Fin 5⊕Fin 2=>X)).symm.trans (MeasurableEquiv.piCongrLeft (fun _:Fin 7=>X) finSumFinEquiv))
theorem seven_product (μ:Measure X)[SigmaFinite μ]:
 MeasurePreserving (sevenEquiv X) ((Measure.pi (fun _:Fin 5=>μ)).prod (μ.prod μ)) (Measure.pi (fun _:Fin 7=>μ)):=by
  let p:=(MeasurableEquiv.piFinTwo (fun _:Fin 2=>X)).symm
  let e:=MeasurableEquiv.piCongrLeft (fun _:Fin 7=>X) (finSumFinEquiv:Fin 5⊕Fin 2≃Fin 7)
  have L:MeasurePreserving p (μ.prod μ) (Measure.pi (fun _:Fin 2=>μ)):=(measurePreserving_piFinTwo (fun _:Fin 2=>μ)).symm
  have K:MeasurePreserving e (Measure.pi (fun _:Fin 5⊕Fin 2=>μ)) (Measure.pi (fun _:Fin 7=>μ)):=
    measurePreserving_piCongrLeft (fun _:Fin 7=>μ) (finSumFinEquiv : Fin 5⊕Fin 2≃Fin 7)
  exact (K.comp (measurePreserving_sumPiEquivProdPi_symm (fun _:Fin 5⊕Fin 2=>μ))).comp ((MeasurePreserving.id _).prod L)
theorem seven_entry (p:(Fin 5→X)×(X×X))(i:Fin 7):
 sevenEquiv X p i=![p.1 0,p.1 1,p.1 2,p.1 3,p.1 4,p.2.1,p.2.2] i:=by
  fin_cases i <;>rfl
#print axioms seven_product
end LQG.Continuum.HanReflect
