import LQG.Continuum.HanTwoSliceStack
import LQG.Continuum.HanReflectionHaarLaw
import LQG.Continuum.HanGramIntegration
/-! A nonnegative *signed* partition function for genuine microscopic
Lorentzian spin-foam stacks with two periodic time slices. Spatial
directions can be arbitrary translations in a finite abelian group.
No absolute-value replacement or infrared cutoff is used. -/
noncomputable section
open MeasureTheory Complex Finset
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem signed_two_slice (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):
 0≤(∫Z,fullModel (spacetime D) A l g Z ∂siteMeasure (pairV S)).re:=by
  let μ:=siteMeasure S
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  letI : IsLocallyFiniteMeasure starHaar:=by unfold starHaar;infer_instance
  letI : IsLocallyFiniteMeasure μ:=by unfold μ siteMeasure;infer_instance
  have H:=assemble_law (S:=S)
  have M:=full_L1 (spacetime D) ha p g
  have I:Integrable (Function.uncurry (sliced D A l g)) (μ.prod μ):=H.integrable_comp_of_integrable M
  have Q:=unbounded_gram (μ:=μ) (slab_gram D ha p g) I
  have law:(∫z:Layer S×Layer S,sliced D A l g z.1 z.2 ∂μ.prod μ)=∫Z,fullModel (spacetime D) A l g Z ∂siteMeasure (pairV S):=by
    rw [←H.map_eq]
    exact (integral_map H.measurable.aemeasurable (full_cont (spacetime D) A l g).aestronglyMeasurable).symm
  rwa [law] at Q
theorem signed_two_slice_real (D:Fin 3→S)(A:ℕ)(l g:ℝ):
 ((∫Z,fullModel (spacetime D) A l g Z ∂siteMeasure (pairV S)).re:ℂ)=∫Z,fullModel (spacetime D) A l g Z ∂siteMeasure (pairV S):=by
  have e:fullModel (spacetime D) A l g=(fun Z=>(↑(fullModel (spacetime D) A l g Z).re:ℂ)):=by
    funext Z;exact (full_reality (spacetime D) A l g Z).symm
  conv_lhs => rw [e]
  rw [integral_complex_ofReal,ofReal_re]
  rw [←integral_complex_ofReal];apply integral_congr_ae;exact Filter.Eventually.of_forall (full_reality _ _ _ _)
#print axioms signed_two_slice
#print axioms signed_two_slice_real
end LQG.Continuum.HanReflect
