import LQG.Kinematics.AnalyticTranslationSeparation
import Mathlib.Topology.Algebra.Module.Cardinality
/-! The only ordinary vectors fixed by the full atlas stabilizer are the
AL vacua. In fact strong continuity under just vertical translations forces
this conclusion, for arbitrary (possibly non-cylindrical) L² vectors. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.DiffVacuum
open PL MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
def mean (v:Hilbert):ℂ:=∫a,v a ∂Curved.law
def vac (c:ℂ):Hilbert:=Lp.const 2 Curved.law c
theorem vac_inner (c:ℂ) (v:Hilbert):inner ℂ (vac c) v=mean v*star c:=by
  rw [L2.inner_def,mean,←integral_mul_const];apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 Curved.law c] with x hx
  change inner ℂ (Lp.const 2 Curved.law c x) (v x)=v x*star c;rw [hx,RCLike.inner_apply];rfl
theorem invariant (F:G) (c:ℂ):Symmetry.U F (vac c)=vac c:=by
  apply Lp.ext;let p:=Symmetry.law F
  have x:=Lp.coeFn_compMeasurePreserving (vac c) p
  have y:=p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 Curved.law c)
  filter_upwards [x,y,Lp.coeFn_const 2 Curved.law c] with a hx hy hz;exact hx.trans (hy.trans hz.symm)
theorem shift_unit:shift 0=1:=by
  apply Subtype.ext;apply Homeomorph.ext;intro p
  change (shift 0).val p=p;rw [Symmetry.translate_z];funext i;fin_cases i <;> simp
theorem coefficient (u v:Hilbert):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,inner ℂ (Symmetry.U (shift t) u) v=mean v*star (mean u):=by
  let f:=fun a=>star (u a)
  have mf:Measurable f:=continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable
  have mv:Measurable v:=(Lp.stronglyMeasurable v).measurable
  obtain ⟨B,c,h⟩:=observables f v mf mv
  refine ⟨B,c,?_⟩;intro t safe
  let p:=Symmetry.law (shift t)
  have mp:=mf.comp p.measurable
  have e:=(h t safe).symm.integral_fun_mul_eq_mul_integral mv.aestronglyMeasurable mp.aestronglyMeasurable
  have q:=integral_map p.measurable.aemeasurable (mf.aestronglyMeasurable (μ:=Curved.law.map (Symmetry.pull (shift t))))
  rw [p.map_eq] at q
  have hc:(∫a,f a ∂Curved.law)=star (mean u):=integral_conj
  rw [L2.inner_def]
  calc _=∫a,v a*(f ∘ Symmetry.pull (shift t)) a ∂Curved.law:=by
         apply integral_congr_ae;filter_upwards [Lp.coeFn_compMeasurePreserving u p] with a hx
         change inner ℂ (Lp.compMeasurePreserving _ p u a) (v a)=_;rw [hx,RCLike.inner_apply];rfl
       _=mean v*(∫a,f (Symmetry.pull (shift t) a) ∂Curved.law):=e
       _=_:=by rw [←q,hc]
theorem continuous_iff (u:Hilbert):ContinuousAt (fun t=>Symmetry.U (shift t) u) 0 ↔ u=vac (mean u):=by
  constructor
  · intro hu;apply ext_inner_right ℂ;intro v
    obtain ⟨B,cb,h⟩:=coefficient u v
    have hc:ContinuousAt (fun t=>inner ℂ (Symmetry.U (shift t) u) v) 0:=hu.inner continuousAt_const
    have eq:inner ℂ (Symmetry.U (shift 0) u) v∈closure ({mean v*star (mean u)}:Set ℂ):=hc.continuousWithinAt.mem_closure (cb.dense_compl ℝ 0) (fun t ht=>h t ht)
    rw [closure_singleton,shift_unit,Symmetry.U_one] at eq;rwa [vac_inner]
  · intro h;have c:(fun t=>Symmetry.U (shift t) u)=(fun _:ℝ=>u):=funext (fun t=>(congrArg (Symmetry.U (shift t)) h).trans ((invariant _ _).trans h.symm))
    rw [c];exact continuousAt_const
theorem only_vacuum (u:Hilbert):(∀F:G,Symmetry.U F u=u) ↔ u=vac (mean u):=by
  constructor
  · intro h;apply (continuous_iff _).mp
    rw [show (fun t=>Symmetry.U (shift t) u)=(fun _:ℝ=>u) from funext (fun t=>h _)];exact continuousAt_const
  · intro h F;exact (congrArg (Symmetry.U F) h).trans ((invariant F _).trans h.symm)
theorem gauss_diff (u:SpinChart.fixed):(∀F:G,Symmetry.fixedUnitary F u=u) ↔ u.val=vac (mean u.val):=by
  rw [←only_vacuum];constructor
  · intro h F;exact congrArg Subtype.val (h F)
  · intro h F;exact Subtype.ext (h F)
#print axioms coefficient
#print axioms continuous_iff
#print axioms gauss_diff
end LQG.Kinematics.Graph.Curved.Atlas.DiffVacuum

