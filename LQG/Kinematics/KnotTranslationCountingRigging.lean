import LQG.Kinematics.FourContactTranslationOrbit
import LQG.Kinematics.SharedKnotFullALReadout
import Mathlib.Probability.Independence.Integration
/-! Rigging on the vertical-translation orbit of the genuine knotted
two-carrier network, not a continuum Haar average over coordinates.
Different translates share no full carrier as established by the
vertical test line; intersections, if any, only identify spatial gauge
points. Thus the AL marginal on this family has one independent
two-carrier sample per distinct height. For centered bounded cylinders,
the coset-counting sum is supported at exactly one possible translate
and equals the original same-graph Gram. Lebesgue averaging over
displacements instead gives zero. -/
noncomputable section
namespace LQG.Kinematics.Graph.SharedKnotHaar.Vertical
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open Trefoil.TorusKnot.Intersection.Four
abbrev Sample:=ℝ→Input
local instance: IsProbabilityMeasure SharedKnotHaar.law:=by unfold SharedKnotHaar.law;infer_instance
def world:Measure Sample:=infinitePi fun _=>SharedKnotHaar.law
def value (f:Input→ℝ) (a:ℝ) (w:Sample):ℝ:=f (w a)
def ketPair (f g:Input→ℝ) (a b:ℝ):ℝ:=∫w:Sample,value f a w*value g b w ∂world
theorem at_law (a:ℝ):HasLaw (fun w:Sample=>w a) SharedKnotHaar.law world:=
  (measurePreserving_eval_infinitePi (fun _:ℝ=>SharedKnotHaar.law) a).hasLaw
theorem actual_pair (f g:Input→ℝ) (hf:Measurable f) (hg:Measurable g) (center:∫u,f u ∂SharedKnotHaar.law=0)
    (a b:ℝ):ketPair f g a b=if a=b then ∫u,f u*g u ∂SharedKnotHaar.law else 0:=by
  by_cases same:a=b
  · subst b;rw [if_pos rfl];exact (at_law a).integral_comp (hf.mul hg).aestronglyMeasurable
  · rw [if_neg same];unfold ketPair
    have indep:=iIndepFun_infinitePi (P:=fun _:ℝ=>SharedKnotHaar.law)
      (X:=fun _ (u:Input)=>u) (fun _=>measurable_id)
    have pair:IndepFun (value f a) (value g b) world:=(indep.indepFun same).comp hf hg
    have mf:Measurable (value f a):=hf.comp (measurable_pi_apply a)
    have mg:Measurable (value g b):=hg.comp (measurable_pi_apply b)
    rw [pair.integral_fun_mul_eq_mul_integral mf.aestronglyMeasurable mg.aestronglyMeasurable,
      show (∫w,value f a w ∂world)=∫u,f u ∂SharedKnotHaar.law from (at_law a).integral_comp hf.aestronglyMeasurable,
      center,zero_mul]
theorem sum_positions (f g:Input→ℝ) (hf:Measurable f) (hg:Measurable g) (center:∫u,f u ∂SharedKnotHaar.law=0)
    (a b:ℝ):HasSum (fun t:ℝ=>ketPair f g (t+a) b) (∫u,f u*g u ∂SharedKnotHaar.law):=by
  let d:=b-a
  have all (t:ℝ):ketPair f g (t+a) b=if t=d then ∫u,f u*g u ∂SharedKnotHaar.law else 0:=by
    rw [actual_pair f g hf hg center,show t+a=b ↔ t=d by dsimp [d];constructor <;> intro e <;> linarith]
  have diag:ketPair f g (d+a) b=∫u,f u*g u ∂SharedKnotHaar.law:=by rw [all,if_pos rfl]
  rw [←diag];exact hasSum_single d (fun t ne=>by rw [all,if_neg ne])
theorem atomless_zero (f g:Input→ℝ) (hf:Measurable f) (hg:Measurable g) (center:∫u,f u ∂SharedKnotHaar.law=0)
    (a b:ℝ):(∫t:ℝ,ketPair f g (t+a) b)=0:=by
  apply integral_eq_zero_of_ae
  filter_upwards [show ∀ᵐt:ℝ ∂volume,t≠b-a by simp] with t ne
  rw [actual_pair f g hf hg center,if_neg (by intro eq;apply ne;linarith)]
theorem distinct_physical {l r:ℝ} (h:Trefoil.Radii l r) {a b:ℝ} (diff:a≠b) (i j:Bool):
    ∃p,Translate.support l r a i p ∧ ¬Translate.support l r b j p:=Translate.no_shared_carrier h _ _ diff _ _
#print axioms actual_pair
#print axioms sum_positions
#print axioms atomless_zero
end LQG.Kinematics.Graph.SharedKnotHaar.Vertical
