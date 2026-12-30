import LQG.Continuum.HanMeasuredDefectDensity
import LQG.Continuum.HanSignedProbabilityLoss
/-! Normalized positive measure behind the full absolute integral and
a uniform relation between an empirical defect event and a one-face
probability. Only an exact translation symmetry, not independence,
is needed to turn a density bound into a tagged bound. -/
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
def ensemble (δ:Axis→V)(t g:ℝ)(m:ℕ):Measure (CubeStar.Field V):=
 (absMass δ t g m)⁻¹ • (siteMeasure V).withDensity (fun X=>‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ)
theorem ensemble_probability {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):IsProbabilityMeasure (ensemble δ t g m):=by
  refine ⟨?_⟩;unfold ensemble
  have h:=ENNReal.toReal_pos_iff.mp (absMass_real_pos ht δ g hm)
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne
theorem ensemble_real (δ:Axis→V)(t g:ℝ)(m:ℕ){E:Set (CubeStar.Field V)}(em:MeasurableSet E):
 (ensemble δ t g m).real E=absProbability δ t g m E:=by
  simp only [measureReal_def,ensemble,Measure.smul_apply,smul_eq_mul,withDensity_apply _ em,ENNReal.toReal_mul,ENNReal.toReal_inv,absProbability,tailMass,div_eq_inv_mul]
def hits {X I:Type*}[Fintype I](E:I→Set X)(x:X):Finset I:=by classical exact univ.filter (fun i=>x∈E i)
theorem equal_tag_bound {X I:Type*}[MeasurableSpace X][Fintype I][Nonempty I]
 (μ:Measure X)[IsProbabilityMeasure μ](E:I→Set X)(e:∀i,MeasurableSet (E i)){A:Set X}(hA:MeasurableSet A){p:ℝ}
 (EQ:∀i,μ.real (E i)=p){k:ℕ}(kp:0<k)(cover:∀x,Fintype.card I≤k*(hits E x).card→x∈A):
 p≤1/(k:ℝ)+μ.real A:=by
  classical
  let n:ℝ:=Fintype.card I;have np:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  let f(i:I)(x:X):ℝ:=(E i).indicator 1 x
  let a(x:X):ℝ:=A.indicator 1 x
  have M(i):Integrable (f i) μ:=(integrable_const (1:ℝ)).indicator (e i)
  have ma:Integrable a μ:=(integrable_const (1:ℝ)).indicator hA
  have point(x:X):(∑i:I,f i x)≤n/(k:ℝ)+n*a x:=by
    have count:(∑i:I,f i x)=((hits E x).card:ℝ):=by
      unfold f hits;simp only [Set.indicator_apply,Pi.one_apply,←Finset.sum_filter,Finset.sum_const,one_mul,nsmul_eq_mul,mul_one]
    rw [count];by_cases y:x∈A
    · have aa:a x=1:=Set.indicator_of_mem y _
      have le:((hits E x).card:ℝ)≤n:=by dsimp [n];exact_mod_cast Finset.card_le_univ (hits E x)
      rw [aa,mul_one];linarith [div_nonneg np.le kr.le]
    · have aa:a x=0:=Set.indicator_of_notMem y _
      have lt:k*(hits E x).card<Fintype.card I:=lt_of_not_ge (fun h=>y (cover x h))
      rw [aa,mul_zero,add_zero,le_div_iff₀ kr,mul_comm];dsimp [n];exact_mod_cast lt.le
  have H:=integral_mono (integrable_finsetSum _ (fun i _=>M i)) ((integrable_const _).add (ma.const_mul n)) point
  have ef(i): (∫x,f i x ∂μ)=p:=(integral_indicator_one (e i)).trans (EQ i)
  have ea:(∫x,a x ∂μ)=μ.real A:=integral_indicator_one hA
  change (∫x,∑i,f i x ∂μ)≤∫x,n/(k:ℝ)+n*a x ∂μ at H
  rw [integral_finsetSum _ (fun i _=>M i),integral_add (integrable_const _) (ma.const_mul n),integral_const_mul,ea,integral_const] at H
  have mu:μ.real Set.univ=1:=by simp [measureReal_def]
  simp only [ef,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mu,one_smul] at H
  change n*p≤n/(k:ℝ)+n*μ.real A at H
  apply (mul_le_mul_iff_right₀ np).mp;calc n*p≤n/(k:ℝ)+n*μ.real A:=H
                                   _=n*(1/(k:ℝ)+μ.real A):=by ring
#print axioms ensemble_probability
#print axioms equal_tag_bound
end LQG.Continuum.HanBulk
