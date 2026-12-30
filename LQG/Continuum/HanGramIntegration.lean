import LQG.Continuum.HanFiniteGramFeatures
import LQG.Continuum.HanSignedVacuum
/-! Positivity survives removal of both correlated Lorentz radial cutoffs:
finite continuous Gram features need only be integrable on compact sets,
since the full product integrand already has its own absolute majorant. -/
noncomputable section
open MeasureTheory Set Complex Filter Finset
open scoped Topology ComplexConjugate
namespace LQG.Continuum.HanReflect
variable {X:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X]
variable {μ:Measure X}[SFinite μ][IsLocallyFiniteMeasure μ]
theorem compact_gram {F:X→X→ℂ}(h:PD F){T:Set X}(ct:IsCompact T):
 0 ≤ (∫p in T×ˢT,F p.1 p.2 ∂μ.prod μ).re:=by
  classical
  obtain ⟨I,fi,c,u,z,E⟩:=h;letI:=fi
  let ν:=μ.restrict T
  have iu(i:I):Integrable (u i) ν:=(u i).continuous.continuousOn.integrableOn_compact ct
  have ju(i:I):Integrable (fun x=>conj (u i x)) ν:=(Complex.continuous_conj.comp (u i).continuous).continuousOn.integrableOn_compact ct
  have hterm(i:I):Integrable (fun p:X×X=>(c i:ℂ)*((u i p.1)*conj (u i p.2))) (ν.prod ν):=((iu i).mul_prod (ju i)).const_mul _
  have idterm(i:I):(∫p:X×X,(c i:ℂ)*((u i p.1)*conj (u i p.2)) ∂ν.prod ν)=↑(c i*normSq (∫x,u i x ∂ν)):=by
    rw [integral_const_mul,integral_prod_mul (μ:=ν) (ν:=ν) (fun x:X=>u i x) (fun x:X=>conj (u i x)),integral_conj,Complex.mul_conj,Complex.ofReal_mul]
  rw [←Measure.prod_restrict]
  change 0 ≤ (∫p:X×X,F p.1 p.2 ∂ν.prod ν).re
  simp_rw [E,mul_assoc];rw [integral_finsetSum _ (fun i _=>hterm i)]
  simp_rw [idterm,←Complex.ofReal_sum,Complex.ofReal_re]
  exact sum_nonneg (fun i _=>mul_nonneg (z i) (normSq_nonneg _))
theorem unbounded_gram [SigmaCompactSpace X] {F:X→X→ℂ}(h:PD F)(integ:Integrable (Function.uncurry F) (μ.prod μ)):
 0 ≤ (∫p:X×X,F p.1 p.2 ∂μ.prod μ).re:=by
  let T:=compactCovering X
  let S:ℕ→Set (X×X):=fun n=>T n×ˢT n
  have c(n:ℕ):IsCompact (T n):=isCompact_compactCovering X n
  have e:(⋃n,S n)=Set.univ:=by simp only [S,T,iUnion_prod_of_monotone (compactCovering_subset X) (compactCovering_subset X),iUnion_compactCovering,univ_prod_univ]
  have M:Monotone S:=fun _ _ a=>Set.prod_mono (compactCovering_subset X a) (compactCovering_subset X a)
  have I:IntegrableOn (Function.uncurry F) (⋃n,S n) (μ.prod μ):=integ.integrableOn
  have L:=tendsto_setIntegral_of_monotone (fun n=>(c n).measurableSet.prod (c n).measurableSet) M I
  rw [e,Measure.restrict_univ] at L
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp L) (Eventually.of_forall (fun n=>compact_gram (μ:=μ) h (c n)))
#print axioms compact_gram
#print axioms unbounded_gram
end LQG.Continuum.HanReflect
