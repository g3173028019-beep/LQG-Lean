import LQG.Kinematics.NonredundantFlags
import Mathlib.Probability.ProductMeasure
/-! If multiplication by a fresh Haar frame randomizes an observable
while leaving another unchanged, their actual joint law is product Haar.
Works even when their other flags overlap, as happens for shifted loops. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Fresh
open PL MeasureTheory MeasureTheory.Measure
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Bank:=Inc→SU2
abbrev P:=Infinite.edgeLaw Inc
def bump (i:Inc) (u:SU2) (w:Bank) (j:Inc):SU2:=w j*(if j=i then u else 1)
theorem meas (i:Inc):Measurable (fun z:Bank×SU2=>bump i z.2 z.1):=by
  apply measurable_pi_iff.mpr;intro j;by_cases eq:j=i
  · simp only [bump,ite_eq_left eq];fun_prop
  · simp only [bump,ite_eq_right eq,mul_one];fun_prop
theorem fibre (i:Inc) (u:SU2):MeasurePreserving (bump i u) P P:=by
  let m (j:Inc):MeasurePreserving (fun v:SU2=>v*(if j=i then u else 1)) H H:=measurePreserving_mul_right H _
  refine ⟨measurable_pi_iff.mpr (fun j=>(m j).measurable.comp (measurable_pi_apply j)),?_⟩
  unfold bump P Infinite.edgeLaw;rw [infinitePi_map_pi (fun _:Inc=>H) (fun j=>(m j).measurable)];simp_rw [(m _).map_eq]
theorem resample (i:Inc):MeasurePreserving (fun z:Bank×SU2=>bump i z.2 z.1) (P.prod H) P:=by
  have m:Measurable (Function.uncurry (bump i)):=by
    change Measurable ((fun z:Bank×SU2=>bump i z.2 z.1) ∘ (Prod.swap:SU2×Bank→Bank×SU2))
    exact (meas i).comp measurable_swap
  have k:MeasurePreserving (fun z:SU2×Bank=>(z.1,bump i z.1 z.2)) (H.prod P) (H.prod P):=
    (MeasurePreserving.id H).skew_product (g:=bump i) m (Filter.Eventually.of_forall (fun u=>(fibre i u).map_eq))
  exact measurePreserving_snd.comp (k.comp measurePreserving_swap)
theorem conditional (i:Inc) (f:Bank→SU2) (mf:Measurable f) (mix:∀w,MeasurePreserving (fun u=>f (bump i u w)) H H):
    MeasurePreserving (fun z:Bank×SU2=>(z.1,f (bump i z.2 z.1))) (P.prod H) (P.prod H):=
  (MeasurePreserving.id P).skew_product (g:=fun w u=>f (bump i u w)) (by
    change Measurable (f ∘ (fun z:Bank×SU2=>bump i z.2 z.1));exact mf.comp (meas i)) (Filter.Eventually.of_forall (fun w=>(mix w).map_eq))
theorem marginal (i:Inc) (f:Bank→SU2) (mf:Measurable f) (mix:∀w,MeasurePreserving (fun u=>f (bump i u w)) H H):MeasurePreserving f P H:=by
  refine ⟨mf,?_⟩;rw [←(resample i).map_eq,Measure.map_map mf (meas i)]
  exact (measurePreserving_snd.comp (conditional i f mf mix)).map_eq
theorem pair (i:Inc) (g f:Bank→SU2) (mg:MeasurePreserving g P H) (mf:Measurable f)
    (keep:∀w u,g (bump i u w)=g w) (mix:∀w,MeasurePreserving (fun u=>f (bump i u w)) H H):
    MeasurePreserving (fun w=>(g w,f w)) P (H.prod H):=by
  have M:=mg.measurable.prodMk mf
  refine ⟨M,?_⟩;rw [←(resample i).map_eq,Measure.map_map M (meas i)]
  have c:MeasurePreserving (fun z:Bank×SU2=>(g z.1,f (bump i z.2 z.1))) (P.prod H) (H.prod H):=(mg.prod (MeasurePreserving.id H)).comp (conditional i f mf mix)
  convert c.map_eq using 1
  exact congrArg (fun k:Bank×SU2→SU2×SU2=>Measure.map k (P.prod H)) (funext (fun z=>Prod.ext (keep z.1 z.2) rfl))
#print axioms resample
#print axioms pair
end LQG.Kinematics.Graph.Curved.Atlas.Fresh

