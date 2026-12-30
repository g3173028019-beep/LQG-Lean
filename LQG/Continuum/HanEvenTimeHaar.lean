import LQG.Continuum.HanEvenTimeCoordinates
import LQG.Continuum.HanReflectionHaarLaw
/-! Pushforward law of arbitrary even temporal slabs: each Lorentz
coordinate occurs exactly once, including both reversed clock rows
and the nontrivial permutation of time halfedges. -/
noncomputable section
open MeasureTheory
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
variable {S:Type*}[Fintype S]
abbrev HalfVolume (S:Type*)(k:ℕ):=Layer (S×Fin (k+1))
def cutLayer {k:ℕ}(X:HalfVolume S k)(i:Fin (k+1)):Layer S:=fun a=>X (a,i)
def clockSites (S:Type*)(k:ℕ):((S×Fin (k+1))⊕(S×Fin (k+1))) ≃ S×Clock k:=
 (Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl S).prodCongr (splitClock k))
def bareClock (k:ℕ)(X Y:HalfVolume S k):CubeStar.Field (S×Clock k):=
 (MeasurableEquiv.piCongrLeft (fun _:S×Clock k=>CubeStar.Config) (clockSites S k))
 ((MeasurableEquiv.sumPiEquivProdPi (fun _:(S×Fin (k+1))⊕(S×Fin (k+1))=>CubeStar.Config)).symm (X,Y))
theorem clock_lo (k:ℕ)(X Y:HalfVolume S k)(a:S)(i:Fin (k+1)):bareClock k X Y (a,lo k i)=X (a,i):=by
  unfold bareClock;change ((MeasurableEquiv.piCongrLeft _ (clockSites S k)) _) (clockSites S k (.inl (a,i)))=_
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply];rfl
theorem clock_hi (k:ℕ)(X Y:HalfVolume S k)(a:S)(i:Fin (k+1)):bareClock k X Y (a,hi k i)=Y (a,i):=by
  unfold bareClock;change ((MeasurableEquiv.piCongrLeft _ (clockSites S k)) _) (clockSites S k (.inr (a,i)))=_
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply];rfl
def frameRev {k:ℕ}(Y:HalfVolume S k):HalfVolume S k:=fun p i=>Y p (revSlot i)
def assembleClock (k:ℕ)(z:HalfVolume S k×HalfVolume S k):CubeStar.Field (S×Clock k):=bareClock k z.1 (frameRev z.2)
theorem clock_law (k:ℕ):
 MeasurePreserving (assembleClock (S:=S) k) ((siteMeasure (S×Fin (k+1))).prod (siteMeasure (S×Fin (k+1)))) (siteMeasure (S×Clock k)):=by
  let μ:=siteMeasure (S×Fin (k+1))
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  have r:MeasurePreserving (frameRev (S:=S) (k:=k)) μ μ:=
    measurePreserving_pi (fun _:S×Fin (k+1)=>starHaar) (fun _=>starHaar) (fun _=>perm_law)
  have c:=((measurePreserving_piCongrLeft (fun _:S×Clock k=>starHaar) (clockSites S k)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _:(S×Fin (k+1))⊕(S×Fin (k+1))=>starHaar)))
  exact c.comp ((MeasurePreserving.id μ).prod r)
#print axioms clock_law
end LQG.Continuum.HanReflect
