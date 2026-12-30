import LQG.Continuum.HanFiniteEvenSlabs
/-! Signed periodic finite-volume partition on arbitrary even temporal
extent, at all finite spin/area cutoffs A≥3, λ>0 and real γ, for the
actual Haar-normalized lattice Lorentz frame variables. -/
noncomputable section
open MeasureTheory Complex Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
theorem integral_gram_herm {X:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X][SecondCountableTopology X]
  {μ:Measure X}[SFinite μ]{K:X→X→ℂ}(h:PD K):
  conj (∫z:X×X,K z.1 z.2 ∂μ.prod μ)=∫z:X×X,K z.1 z.2 ∂μ.prod μ:=by
  rw [←integral_conj]
  have P:MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ):=Measure.measurePreserving_swap
  have E:(fun z:X×X=>conj (K z.1 z.2))=Function.uncurry K ∘Prod.swap:=by funext z;exact gram_herm h _ _
  rw [E]
  exact (P.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (Function.uncurry K))
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem signed_even_cycle (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):
 0≤(∫Z,fullModel (directions D (1:Clock k)) A l g Z ∂siteMeasure (S×Clock k)).re:=by
  let μ:=siteMeasure (S×Fin (k+1))
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  letI : IsLocallyFiniteMeasure starHaar:=by unfold starHaar;infer_instance
  letI : IsLocallyFiniteMeasure μ:=by unfold μ siteMeasure;infer_instance
  have H:=clock_law (S:=S) k
  have M:=full_L1 (directions D (1:Clock k)) ha p g
  have I:Integrable (Function.uncurry (cyclicKernel k D A l g)) (μ.prod μ):=H.integrable_comp_of_integrable M
  have Q:=unbounded_gram (μ:=μ) (cyclic_gram k D ha p g) I
  rw [←H.map_eq,integral_map H.measurable.aemeasurable (full_cont (directions D (1:Clock k)) A l g).aestronglyMeasurable]
  exact Q
#print axioms signed_even_cycle
#print axioms integral_gram_herm
end LQG.Continuum.HanReflect
