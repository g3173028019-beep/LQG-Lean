import LQG.Kinematics.FullDiffTranslationIndependence
import Mathlib.Topology.Algebra.Module.Cardinality
/-! Weak continuity for any nonzero Euclidean translation direction is
equivalent to being the AL vacuum, on the enlarged holonomy Hilbert
space and its gauge-invariant subspace. This concerns normal Hilbert
vectors, not distributional Gauss-plus-Diff states. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Translation
open PL MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def mean (v:Hilbert):ℂ:=∫a,v a ∂law
def vac (c:ℂ):Hilbert:=Lp.const 2 law c
theorem vac_inner (c:ℂ) (v:Hilbert):inner ℂ (vac c) v=mean v*star c:=by
  rw [L2.inner_def,mean,←integral_mul_const];apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 law c] with x hx
  change inner ℂ (Lp.const 2 law c x) (v x)=v x*star c;rw [hx,RCLike.inner_apply];rfl
theorem invariant (F:Diff) (c:ℂ):U F (vac c)=vac c:=by
  apply Lp.ext;let p:=covariant F
  have x:=Lp.coeFn_compMeasurePreserving (vac c) p
  have y:=p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 law c)
  filter_upwards [x,y,Lp.coeFn_const 2 law c] with a hx hy hz;exact hx.trans (hy.trans hz.symm)
theorem coefficient (d:Point) (j:Fin 3) (hd:d j≠0) (u v:Hilbert):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,inner ℂ (U (shift d t) u) v=mean v*star (mean u):=by
  let f:=fun a=>star (u a)
  have mf:Measurable f:=continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable
  have mv:Measurable v:=(Lp.stronglyMeasurable v).measurable
  obtain ⟨B,c,h⟩:=observables d j hd f v mf mv
  refine ⟨B,c,?_⟩;intro t safe
  let p:=covariant (shift d t)
  have mp:=mf.comp p.measurable
  have e:=(h t safe).symm.integral_fun_mul_eq_mul_integral mv.aestronglyMeasurable mp.aestronglyMeasurable
  have q:=integral_map p.measurable.aemeasurable (mf.aestronglyMeasurable (μ:=law.map (pull (shift d t))))
  rw [p.map_eq] at q
  have hc:(∫a,f a ∂law)=star (mean u):=integral_conj
  rw [L2.inner_def]
  calc _=∫a,v a*(f ∘ pull (shift d t)) a ∂law:=by
         apply integral_congr_ae;filter_upwards [Lp.coeFn_compMeasurePreserving u p] with a hx
         change inner ℂ (Lp.compMeasurePreserving _ p u a) (v a)=_;rw [hx,RCLike.inner_apply];rfl
       _=mean v*(∫a,f (pull (shift d t) a) ∂law):=e
       _=_:=by rw [←q,hc]
theorem weak_iff (d:Point) (j:Fin 3) (hd:d j≠0) (u:Hilbert):
    (∀ v:Hilbert,ContinuousAt (fun t=>inner ℂ (U (shift d t) u) v) 0) ↔ u=vac (mean u):=by
  constructor
  · intro h;apply ext_inner_right ℂ;intro v
    obtain ⟨B,cb,hB⟩:=coefficient d j hd u v
    have eq:inner ℂ (U (shift d 0) u) v∈closure ({mean v*star (mean u)}:Set ℂ):=(h v).continuousWithinAt.mem_closure (cb.dense_compl ℝ 0) (fun t ht=>hB t ht)
    rw [closure_singleton,shift_unit,U_one] at eq;rwa [vac_inner]
  · intro h v;have c:(fun t=>U (shift d t) u)=(fun _:ℝ=>u):=funext (fun t=>(congrArg (U (shift d t)) h).trans ((invariant _ _).trans h.symm))
    have ev:=congrArg (fun f:ℝ→Hilbert=>fun t=>inner ℂ (f t) v) c
    rw [show (fun t=>inner ℂ (U (shift d t) u) v)=(fun _:ℝ=>inner ℂ u v) from ev];exact continuousAt_const
theorem strong_iff (d:Point) (j:Fin 3) (hd:d j≠0) (u:Hilbert):
    ContinuousAt (fun t=>U (shift d t) u) 0 ↔ u=vac (mean u):=by
  constructor
  · exact fun h=>(weak_iff d j hd u).mp (fun _=>h.inner continuousAt_const)
  · intro h;have c:(fun t=>U (shift d t) u)=(fun _:ℝ=>u):=funext (fun t=>(congrArg (U (shift d t)) h).trans ((invariant _ _).trans h.symm))
    rw [c];exact continuousAt_const
theorem only_vacuum (u:Hilbert):(∀F:Diff,U F u=u) ↔ u=vac (mean u):=by
  constructor
  · intro h;let d:Point:=fun _=>1;apply (strong_iff d 0 one_ne_zero u).mp
    rw [show (fun t=>U (shift d t) u)=(fun _:ℝ=>u) from funext (fun t=>h _)];exact continuousAt_const
  · intro h F;exact (congrArg (U F) h).trans ((invariant F _).trans h.symm)
theorem gauss_diff (u:gauss):(∀F:Diff,gauss_unitary F u=u) ↔ u.val=vac (mean u.val):=by
  rw [←only_vacuum];constructor
  · intro h F;exact congrArg Subtype.val (h F)
  · intro h F;exact Subtype.ext (h F)
#print axioms coefficient
#print axioms weak_iff
#print axioms gauss_diff
end LQG.Kinematics.Graph.AnalyticLines.Translation

