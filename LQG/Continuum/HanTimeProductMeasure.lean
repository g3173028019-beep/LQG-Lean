import LQG.Continuum.HanArbitraryTimeCycle
import Mathlib.MeasureTheory.Integral.Pi
/-! Layering the seven-site Lorentz product Haar measure on arbitrary
clock groups, proven on true coordinate rectangles. -/
noncomputable section
open MeasureTheory Set Finset
namespace LQG.Continuum.HanReflect
open CubeStar
variable {S T:Type*}[Fintype S][Fintype T]
def flattenTime (x:T→Layer S):CubeStar.Field (S×T):=fun z=>x z.2 z.1
theorem flatten_measurable:Measurable (flattenTime (S:=S) (T:=T)):=measurable_pi_lambda (fun q:S×T=>(measurable_pi_apply q.1).comp (measurable_pi_apply q.2))
theorem flatten_law:MeasurePreserving (flattenTime (S:=S) (T:=T)) (Measure.pi (fun _:T=>siteMeasure S)) (siteMeasure (S×T)):=by
  letI : SigmaFinite (siteMeasure S):=by unfold siteMeasure;infer_instance
  refine ⟨flatten_measurable,(Measure.pi_eq (μ:=fun _:S×T=>starHaar) (fun r hr=>?_)).symm⟩
  have M:MeasurableSet (Set.pi Set.univ r):=MeasurableSet.pi Set.countable_univ (fun i _=>hr i)
  rw [Measure.map_apply flatten_measurable M]
  have E:flattenTime ⁻¹' (Set.pi Set.univ r)=Set.pi Set.univ (fun t:T=>Set.pi Set.univ (fun a:S=>r (a,t))):=by
    ext x;simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall];constructor
    · intro h t a;exact h a t
    · intro h a t;exact h t a
  rw [E,Measure.pi_pi,Fintype.prod_prod_type];unfold siteMeasure
  simp_rw [Measure.pi_pi];rw [Finset.prod_comm]
#print axioms flatten_law
end LQG.Continuum.HanReflect
