import LQG.Continuum.HanEvenReflectionPositivity
import LQG.Continuum.HanChessboardRate
import LQG.Continuum.HanSpacetimeRotation
/-! One actual half-rectangle reflection estimate uses ALL seven
noncompact Lorentz factors and the signed finite face stack. Extend
the old positive quadratic OS form to an inequality controlling a
single non-squared real observable. The measure in this file is not
the positive absolute ensemble. Subsequent reflected copies can be
polynomials of both signs. Mathlib source, not a new stock receipt. -/
noncomputable section
open MeasureTheory Finset Complex
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
variable {S:Type*}[Fintype S][AddCommGroup S]
abbrev HR (S:Type*)[Fintype S][AddCommGroup S](k:ℕ):=HalfVolume S k
def HMeasure (S:Type*)[Fintype S][AddCommGroup S](k:ℕ):Measure (HR S k×HR S k):=
 (siteMeasure (S×Fin (k+1))).prod (siteMeasure (S×Fin (k+1)))
def weight (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(p:HR S k×HR S k):ℝ:=
 (cyclicKernel k D A l g p.1 p.2).re
def hReal (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(F:HR S k×HR S k→ℝ):ℝ:=
 ∫p,F p*weight k D A l g p ∂HMeasure S k

theorem symmetric_weight (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(lp:0<l)
 (g:ℝ)(p:HR S k×HR S k):
 weight k D A l g p.swap=weight k D A l g p:=by
 simpa only [weight,Complex.conj_re] using
   (congrArg Complex.re (gram_herm (cyclic_gram k D ha lp g) p.1 p.2)).symm
theorem reflected_linear (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(lp:0<l)
 (g:ℝ)(F:HR S k→ℝ):
 hReal k D A l g (fun p=>F p.2)=hReal k D A l g (fun p=>F p.1):=by
 let μ:=siteMeasure (S×Fin (k+1))
 letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
 have P:MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ):=Measure.measurePreserving_swap
 calc _ = ∫p,(F p.1*weight k D A l g p) ∂Measure.map Prod.swap (μ.prod μ):=by
          rw [←P.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
          simp only [hReal,HMeasure,Function.comp_apply,Prod.swap_fst,symmetric_weight k D ha lp]
      _ = _:=by rw [P.map_eq];rfl

theorem half_OS_real (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(lp:0<l)
 (g:ℝ)(f:C(HR S k,ℝ)){B:ℝ}(bound:∀x,|f x|≤B):
 0≤hReal k D A l g (fun p=>f p.1*f p.2):=by
 let μ:=siteMeasure (S×Fin (k+1))
 letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
 letI : IsLocallyFiniteMeasure starHaar:=by unfold starHaar;infer_instance
 letI : IsLocallyFiniteMeasure μ:=by unfold μ siteMeasure;infer_instance
 let fc:C(HR S k,ℂ):=⟨fun x=>(f x:ℂ),continuous_ofReal.comp f.continuous⟩
 let K:=cyclicKernel k D A l g
 have pd:=mul_PD (atom fc) (cyclic_gram k D ha lp g)
 have W:Integrable (Function.uncurry K) (μ.prod μ):=(clock_law (S:=S) k).integrable_comp_of_integrable
   (full_L1 (directions D (1:Clock k)) ha lp g)
 have C:Continuous (fun p:HR S k×HR S k=>fc p.1*conj (fc p.2)):=
   (fc.continuous.comp continuous_fst).mul (continuous_conj.comp (fc.continuous.comp continuous_snd))
 have A0(x):‖fc x‖≤B:=by simpa [fc,Complex.norm_real,Real.norm_eq_abs] using bound x
 have SI:Integrable (fun p:HR S k×HR S k=>(fc p.1*conj (fc p.2))*K p.1 p.2) (μ.prod μ):=
   W.bdd_mul C.aestronglyMeasurable (Filter.Eventually.of_forall (fun p=>by
     rw [norm_mul,norm_conj];exact mul_le_mul (A0 _) (A0 _) (norm_nonneg _) ((norm_nonneg _).trans (A0 _))))
 have H:=unbounded_gram (μ:=μ) pd SI
 rw [←integral_re SI] at H
 simpa only [hReal,HMeasure,weight,fc,K,Complex.conj_ofReal,←ofReal_mul,
  Complex.ofReal_mul_re] using H

/-- Exact positivity derivation for any bounded real half observable.
The algebraic reflection and its constants are explicit. -/
theorem genuine_one_cut (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(lp:0<l)
 (g:ℝ)(f:C(HR S k,ℝ)){B:ℝ}(bound:∀x,|f x|≤B)
 (pos:0<hReal k D A l g (fun _=>1)):
 let Z:=hReal k D A l g (fun _=>1)
 let a:=hReal k D A l g (fun p=>f p.1)
 let d:=hReal k D A l g (fun p=>f p.1*f p.2)
 a^2≤Z*d:=by
 let μ:=siteMeasure (S×Fin (k+1))
 letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
 let w:=weight k D A l g
 have W:Integrable w (HMeasure S k):=
  ((clock_law (S:=S) k).integrable_comp_of_integrable
    (full_L1 (directions D (1:Clock k)) ha lp g)).re
 let Z:=hReal k D A l g (fun _=>1)
 let a:=hReal k D A l g (fun p=>f p.1)
 let d:=hReal k D A l g (fun p=>f p.1*f p.2)
 let c:=a/Z
 let F:C(HR S k,ℝ):=f-ContinuousMap.const _ c
 have fB(x):‖f x‖≤B:=by simpa only [Real.norm_eq_abs] using bound x
 have L:Integrable (fun p:HR S k×HR S k=>f p.1*w p) (HMeasure S k):=
  W.bdd_mul (f.continuous.comp continuous_fst).aestronglyMeasurable
   (Filter.Eventually.of_forall (fun p=>fB p.1))
 have R:Integrable (fun p:HR S k×HR S k=>f p.2*w p) (HMeasure S k):=
  W.bdd_mul (f.continuous.comp continuous_snd).aestronglyMeasurable
   (Filter.Eventually.of_forall (fun p=>fB p.2))
 have Q:Integrable (fun p:HR S k×HR S k=>(f p.1*f p.2)*w p) (HMeasure S k):=by
   simpa only [mul_assoc] using R.bdd_mul (f.continuous.comp continuous_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>fB p.1))
 have H:=half_OS_real k D ha lp g F (B:=B+|c|) (fun x=>(abs_sub_le ..).trans
   (add_le_add_right (bound x) _))
 have eq:hReal k D A l g (fun p=>F p.1*F p.2)=d-c*a-c*a+c^2*Z:=by
   have E(p:HR S k×HR S k):(F p.1*F p.2)*w p=
     (f p.1*f p.2)*w p-c*(f p.1*w p)-c*(f p.2*w p)+c^2*w p:=by
      change ((f p.1-c)*(f p.2-c))*w p=_;ring
   have refl:=reflected_linear k D ha lp g (fun p=>f p)
   unfold hReal at refl
   change (∫p,(F p.1*F p.2)*w p ∂HMeasure S k)=_
   simp_rw [E]
   rw [integral_add ((Q.sub (L.const_mul c)).sub (R.const_mul c)) (W.const_mul _),
    integral_sub (Q.sub (L.const_mul c)) (R.const_mul _),
    integral_sub Q (L.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
   simpa only [hReal,w,d,a,Z,one_mul] using congrArg (fun v:ℝ=>d-c*a-c*v+c^2*Z) refl
 rw [eq] at H
 change a^2≤Z*d
 have zp:0<Z:=pos
 dsimp [c] at H
 have PH:=mul_nonneg H zp.le
 field_simp [zp.ne'] at PH
 nlinarith
#print axioms symmetric_weight
#print axioms half_OS_real
#print axioms genuine_one_cut
end LQG.Continuum.HanReflect
