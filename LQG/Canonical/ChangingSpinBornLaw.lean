import LQG.Canonical.ChangingSpinStieltjes
import Mathlib.Analysis.InnerProductSpace.Spectrum
namespace LQG.Canonical.ChangingSpinTree.FiniteBorn
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
def weight(b:OrthonormalBasis ι ℂ E)(e:E)(i:ι):ℝ:=‖inner ℂ (b i) e‖^2
def law(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(e:E):Measure ℝ:=∑i,ENNReal.ofReal (weight b e i) •Measure.dirac (en i)
theorem normalized(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(e:E)(h:‖e‖=1):IsProbabilityMeasure (law b en e):=by
  constructor
  have w:∀i∈(univ:Finset ι),0≤weight b e i:=fun i _=>sq_nonneg _
  simp only [law,_root_.sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg w];unfold weight;rw [b.sum_sq_norm_inner_right,h];norm_num
theorem law_integrable(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(e:E)(f:ℝ→ℝ):Integrable f (law b en e):=by
  apply integrable_finsetSum_measure.mpr;intro i _;exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
theorem observations(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(e:E)(f:ℝ→ℝ):
    (∫t,f t ∂law b en e)=∑i,weight b e i*f (en i):=by
  unfold law;rw [integral_finsetSum_measure (fun i _=>(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl;intro i _;rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (show 0≤weight b e i from sq_nonneg _)];rfl
private theorem diffnorm(l c r:ℝ):‖(l:ℂ)-spectralZ c r‖^2=(l-c)^2+r^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [spectralZ];ring
theorem poisson_eval(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(u e:E)(c r:ℝ)(hr:0<r)
    (row:∀i,inner ℂ (b i) e=((en i:ℂ)-spectralZ c r)*inner ℂ (b i) u):
    (∫t,poisson c r t ∂law b en e)=r*‖u‖^2:=by
  rw [observations,←b.sum_sq_norm_inner_right u,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  unfold weight poisson;rw [row,norm_mul,mul_pow,diffnorm]
  have nz:(en i-c)^2+r^2≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)).ne'
  field_simp [nz]
theorem moment2(b:OrthonormalBasis ι ℂ E)(en:ι→ℝ)(a e:E)(row:∀i,inner ℂ (b i) a=(en i:ℂ)*inner ℂ (b i) e):
    (∫t,t^2 ∂law b en e)=‖a‖^2:=by
  rw [observations,←b.sum_sq_norm_inner_right a];apply Finset.sum_congr rfl;intro i _
  simp only [weight,row,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
#print axioms normalized
#print axioms poisson_eval
#print axioms moment2
end
end LQG.Canonical.ChangingSpinTree.FiniteBorn
