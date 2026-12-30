import LQG.Kinematics.HaarRefinement
import LQG.Kinematics.PrivatePunctureSplitActions
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Group
/-! A finite closed-graph selection theorem: no density, ergodicity or
independence hypothesis is put on the candidate joint law. If (incoming,
spectator) is invariant under each right flux translation of the incoming
coordinates, the first factor is Haar and independent of the spectator.
Adding ordinary Gauss rotations at the newly cut points selects independent
Haar on BOTH halves, also for two-sided insertion conventions. -/
noncomputable section
namespace LQG.Kinematics.Graph.PrivateHaar
open MeasureTheory MeasureTheory.Measure
variable {K S:Type*} [Group K] [MeasurableSpace K] [MeasurableSpace S]
variable [MeasurableMul₂ K] [MeasurableInv K]
variable (H₀:Measure K) [IsProbabilityMeasure H₀] [IsMulLeftInvariant H₀] [IsMulRightInvariant H₀]
def right (k:K) (p:K×S):K×S:=(p.1*k,p.2)
def left (k:K) (p:K×K):K×K:=(p.1,k*p.2)
def both (a b:K) (p:K×K):K×K:=(p.1*a,b*p.2)
def gauss (g:K) (p:K×K):K×K:=(p.1*g⁻¹,g*p.2)

theorem relative_Haar (ν:Measure (K×S)) [IsProbabilityMeasure ν]
    (moves:∀k:K,MeasurePreserving (right (S:=S) k) ν ν):
    ν=H₀.prod (ν.map Prod.snd):=by
  let act (p:(K×S)×K):K×S:=(p.1.1*p.2,p.1.2)
  have twist:MeasurePreserving (fun p:K×(K×S)=>(p.1,right p.1 p.2)) (H₀.prod ν) (H₀.prod ν):=
    (MeasurePreserving.id H₀).skew_product (g:=right) (by unfold right;fun_prop)
      (Filter.Eventually.of_forall fun k=>(moves k).map_eq)
  have first:MeasurePreserving act (ν.prod H₀) ν:=measurePreserving_snd.comp (twist.comp measurePreserving_swap)
  have rep:MeasurePreserving (fun p:(K×S)×K=>(p.1,p.1.1*p.2)) (ν.prod H₀) (ν.prod H₀):=
    (MeasurePreserving.id ν).skew_product (g:=fun p k=>p.1*k) (by fun_prop)
      (Filter.Eventually.of_forall fun p=>(measurePreserving_mul_left H₀ p.1).map_eq)
  have spect:MeasurePreserving (Prod.snd:K×S→S) ν (ν.map Prod.snd):=⟨measurable_snd,rfl⟩
  haveI:IsProbabilityMeasure (ν.map Prod.snd):=(isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have second:MeasurePreserving act (ν.prod H₀) (H₀.prod (ν.map Prod.snd)):=
    measurePreserving_swap.comp ((spect.prod (MeasurePreserving.id H₀)).comp rep)
  exact first.map_eq.symm.trans second.map_eq

theorem normalized_left (ρ:Measure K) [IsProbabilityMeasure ρ]
    (move:∀k:K,MeasurePreserving (fun q:K=>k*q) ρ ρ):ρ=H₀:=by
  have one:MeasurePreserving (fun p:K×K=>p.1*p.2) (H₀.prod ρ) ρ:=
    measurePreserving_snd.comp ((MeasurePreserving.id H₀).skew_product (g:=fun k q=>k*q)
      (by fun_prop) (Filter.Eventually.of_forall fun k=>(move k).map_eq))
  have two:MeasurePreserving (fun p:K×K=>p.1*p.2) (H₀.prod ρ) H₀:=
    measurePreserving_snd.comp (((MeasurePreserving.id ρ).skew_product (g:=fun q k=>k*q)
      (by fun_prop) (Filter.Eventually.of_forall fun q=>(measurePreserving_mul_right H₀ q).map_eq)).comp measurePreserving_swap)
  exact one.map_eq.symm.trans two.map_eq

theorem unique_split (ν:Measure (K×K)) [IsProbabilityMeasure ν]
    (gauge:∀g:K,MeasurePreserving (gauss g) ν ν)
    (flux:∀k:K,∃a b:K,a*b=k ∧ MeasurePreserving (both a b) ν ν):
    ν=H₀.prod H₀:=by
  have r (k:K):MeasurePreserving (right k) ν ν:=by
    obtain ⟨a,b,h,mp⟩:=flux k
    have e:right k=(gauss b⁻¹) ∘ both a b:=by
      rw [←h];funext p;apply Prod.ext <;> dsimp [right,gauss,both] <;> group
    rw [e];exact (gauge b⁻¹).comp mp
  have l (k:K):MeasurePreserving (left k) ν ν:=by
    have e:left k=(right k) ∘ gauss k:=by funext p;apply Prod.ext <;> dsimp [left,right,gauss] <;> group
    rw [e];exact (r k).comp (gauge k)
  let ρ:=ν.map (Prod.snd:K×K→K)
  haveI:IsProbabilityMeasure ρ:=(isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have ml (k:K):MeasurePreserving (fun y:K=>k*y) ρ ρ:=by
    refine ⟨by fun_prop,?_⟩
    have q:=congrArg (fun m:Measure (K×K)=>m.map Prod.snd) (l k).map_eq
    rw [Measure.map_map measurable_snd (l k).measurable] at q
    unfold ρ
    rw [Measure.map_map (by fun_prop) measurable_snd]
    exact q
  exact (relative_Haar H₀ ν r).trans (congrArg (Measure.prod H₀) (normalized_left H₀ ρ ml))
#print axioms relative_Haar
#print axioms unique_split
end LQG.Kinematics.Graph.PrivateHaar
