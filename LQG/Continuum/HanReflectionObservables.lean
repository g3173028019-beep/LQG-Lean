import LQG.Continuum.HanSignedTimeSlab
/-! Osterwalder--Schrader positivity for bounded continuous half-layer
observables of the original seven-frame microscopic signed Haar measure.
Finite two-slice reflection is not geometric OS reconstruction in a
continuum limit. -/
noncomputable section
open MeasureTheory Complex Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem mirror_involutive (Y:Layer S):mirror (mirror Y)=Y:=by
  funext a i;simp [mirror,revSlot]
def insertion (f:C(Layer S,ℂ))(Z:CubeStar.Field (pairV S)):ℂ:=f (layer Z 0)*conj (f (mirror (layer Z 1)))
theorem insert_assembly (f:C(Layer S,ℂ))(p:Layer S×Layer S):insertion f (assemble p)=f p.1*conj (f p.2):=by
  simp only [insertion,assemble,layer0,layer1,mirror_involutive]
theorem insert_cont (f:C(Layer S,ℂ)):Continuous (insertion f):=by
  have c(t:ZMod 2):Continuous (fun Z:CubeStar.Field (pairV S)=>layer Z t):=continuous_pi (fun a=>continuous_apply (a,t))
  have r:Continuous (mirror (S:=S)):=continuous_pi (fun a=>continuous_pi (fun i=>(continuous_apply (revSlot i)).comp (continuous_apply a)))
  exact (f.continuous.comp (c 0)).mul (continuous_conj.comp (f.continuous.comp (r.comp (c 1))))
theorem reflected_integral {D:Fin 3→S}{A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(f:C(Layer S,ℂ)){B:ℝ}(hb:∀x,‖f x‖≤B):
  0≤(∫Z,insertion f Z*fullModel (spacetime D) A l g Z ∂siteMeasure (pairV S)).re:=by
  let μ:=siteMeasure S
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  letI : IsLocallyFiniteMeasure starHaar:=by unfold starHaar;infer_instance
  letI : IsLocallyFiniteMeasure μ:=by unfold μ siteMeasure;infer_instance
  let K:=fun x y:Layer S=>(f x*conj (f y))*sliced D A l g x y
  let F:=fun Z=>insertion f Z*fullModel (spacetime D) A l g Z
  have W:∀Z,‖insertion f Z‖≤B*B:=by intro Z;unfold insertion;rw [norm_mul,norm_conj];exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg (f (layer Z 0))).trans (hb (layer Z 0)))
  have M:Integrable F (siteMeasure (pairV S)):=(full_L1 (spacetime D) ha p g).bdd_mul (insert_cont f).aestronglyMeasurable (Filter.Eventually.of_forall W)
  have c:Continuous F:=(insert_cont f).mul (full_cont (spacetime D) A l g)
  have E:Function.uncurry K=F ∘ assemble:=by funext z;simp only [K,F,Function.uncurry_apply_pair,Function.comp_apply,insert_assembly];rfl
  have H:=assemble_law (S:=S)
  have I:Integrable (Function.uncurry K) (μ.prod μ):=by rw [E];exact H.integrable_comp_of_integrable M
  have Q:=unbounded_gram (μ:=μ) (mul_PD (atom f) (slab_gram D ha p g)) I
  change 0≤(∫z:Layer S×Layer S,Function.uncurry K z ∂μ.prod μ).re at Q
  change 0≤(∫Z,F Z ∂siteMeasure (pairV S)).re
  rw [E] at Q;rw [←H.map_eq,integral_map H.measurable.aemeasurable c.aestronglyMeasurable];exact Q
#print axioms reflected_integral
end LQG.Continuum.HanReflect
