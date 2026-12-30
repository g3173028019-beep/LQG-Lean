import LQG.Continuum.HanSignedEvenCycle
/-! Finite-volume Osterwalder--Schrader semidefinite form of any bounded
continuous observable of a whole half lattice, for spatially and
temporally coupled signed Han stacks on arbitrary even time circles. Both
real nonnegativity and vanishing imaginary part are proven. -/
noncomputable section
open MeasureTheory Complex Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
def front (k:ℕ)(Z:CubeStar.Field (S×Clock k)):HalfVolume S k:=fun q=>Z (q.1,lo k q.2)
def reflectedBack (k:ℕ)(Z:CubeStar.Field (S×Clock k)):HalfVolume S k:=fun q i=>Z (q.1,hi k q.2) (revSlot i)
theorem front_law (k:ℕ)(z:HalfVolume S k×HalfVolume S k):front k (assembleClock k z)=z.1:=by
  funext q;exact clock_lo ..
theorem back_law (k:ℕ)(z:HalfVolume S k×HalfVolume S k):reflectedBack k (assembleClock k z)=z.2:=by
  funext q i;unfold reflectedBack assembleClock;rw [clock_hi];simp [frameRev,revSlot]
def osIntegral (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(f:C(HalfVolume S k,ℂ)):ℂ:=
 ∫Z,(f (front k Z)*conj (f (reflectedBack k Z)))*fullModel (directions D (1:Clock k)) A l g Z ∂siteMeasure (S×Clock k)
theorem nonnegative_OS (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(f:C(HalfVolume S k,ℂ)){B:ℝ}(hb:∀x,‖f x‖≤B):
 0≤(osIntegral k D A l g f).re ∧ conj (osIntegral k D A l g f)=osIntegral k D A l g f:=by
  let μ:=siteMeasure (S×Fin (k+1))
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  letI : IsLocallyFiniteMeasure starHaar:=by unfold starHaar;infer_instance
  letI : IsLocallyFiniteMeasure μ:=by unfold μ siteMeasure;infer_instance
  let W:=fun Z=>f (front k Z)*conj (f (reflectedBack k Z))
  let F:=fun Z=>W Z*fullModel (directions D (1:Clock k)) A l g Z
  let K:=fun x y:HalfVolume S k=>(f x*conj (f y))*cyclicKernel k D A l g x y
  have c1:Continuous (front (S:=S) k):=continuous_pi (fun q=>continuous_apply (q.1,lo k q.2))
  have c2:Continuous (reflectedBack (S:=S) k):=continuous_pi (fun q=>continuous_pi (fun i=>(continuous_apply (revSlot i)).comp (continuous_apply (q.1,hi k q.2))))
  have c:Continuous W:=(f.continuous.comp c1).mul (continuous_conj.comp (f.continuous.comp c2))
  have w:∀Z,‖W Z‖≤B*B:=by intro Z;unfold W;rw [norm_mul,norm_conj];exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg (f (front k Z))).trans (hb _))
  have M:Integrable F (siteMeasure (S×Clock k)):=(full_L1 (directions D (1:Clock k)) ha p g).bdd_mul c.aestronglyMeasurable (Filter.Eventually.of_forall w)
  have e:Function.uncurry K=F ∘ assembleClock k:=by funext z;change _=(f (front k (assembleClock k z))*conj (f (reflectedBack k (assembleClock k z))))*_;rw [front_law,back_law];rfl
  have H:=clock_law (S:=S) k
  have I:Integrable (Function.uncurry K) (μ.prod μ):=by rw [e];exact H.integrable_comp_of_integrable M
  have G:PD K:=mul_PD (atom f) (cyclic_gram k D ha p g)
  have eq:osIntegral k D A l g f=∫z:HalfVolume S k×HalfVolume S k,Function.uncurry K z ∂μ.prod μ:=by
    change (∫Z,F Z ∂siteMeasure (S×Clock k))=_
    have cF:Continuous F:=c.mul (full_cont (directions D (1:Clock k)) A l g)
    rw [←H.map_eq,integral_map H.measurable.aemeasurable cF.aestronglyMeasurable,e];rfl
  rw [eq];exact ⟨unbounded_gram (μ:=μ) G I,integral_gram_herm (μ:=μ) G⟩
#print axioms nonnegative_OS
end LQG.Continuum.HanReflect
