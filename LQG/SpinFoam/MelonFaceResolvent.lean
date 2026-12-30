import LQG.SpinFoam.MelonIncidence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! Exact Abel generating function of **one actual melon face** in the
expanded coherent convention: one face dimension, two coherent angular
resolutions, and two CP¹ propagation prefactors. The inverse sixth
power is before the remaining integrations, not their divergence degree. -/
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory Filter
noncomputable section
def numerator(z:ℂ):ℂ:=1+26*z+66*z^2+26*z^3+z^4
def resolvent(z:ℂ):ℂ:=numerator z/(1-z)^6
lemma face_series {z:ℂ}(h:‖z‖<1):HasSum (fun n:ℕ=>((n:ℂ)+1)^5*z^n) (resolvent z):=by
  have D(k:ℕ):=hasSum_pow_mul_geometric_of_norm_lt_one k h
  have H:=(((((D 5).add ((D 4).mul_left 5)).add ((D 3).mul_left 10)).add ((D 2).mul_left 10)).add ((D 1).mul_left 5)).add (D 0)
  have hz:1-z≠0:=sub_ne_zero.mpr (fun q=>by rw [←q,norm_one] at h;exact h.false)
  convert H using 1
  · ext n;ring
  · unfold resolvent numerator
    norm_num [sum_range_succ,Nat.stirlingSecond,Nat.factorial]
    field_simp [hz];ring
lemma count_integral{F:Type*}[Fintype F](z:F→ℂ)(h:∀i,‖z i‖<1):
    HasSum (fun n:F→ℕ=>∏i,((n i:ℂ)+1)^5*(z i)^n i) (∏i,resolvent (z i)):=by
  classical
  let f:=fun i:F=>fun n:ℕ=>((n:ℂ)+1)^5*z i^n
  have I(i:F):Integrable (f i) Measure.count:=by rw [integrable_count_iff];exact (face_series (h i)).summable.norm
  have eq:Measure.pi (fun _:F=>(Measure.count:Measure ℕ))=Measure.count:=Measure.ext_of_singleton fun _=>by simp
  have J:=Integrable.fintype_prod (μ:=fun _:F=>(Measure.count:Measure ℕ)) I
  rw [eq,integrable_count_iff] at J
  have a:=summable_norm_iff.mp J
  have V: (∑'n:F→ℕ,∏i,f i (n i)) = ∏i,resolvent (z i):=by
    have IC:Integrable (fun n:F→ℕ=>∏i,f i (n i)) Measure.count:=integrable_count_iff.mpr J
    have c:=integral_countable IC;simp [measureReal_def] at c
    rw [←c,←eq,integral_fintype_prod_eq_prod];apply prod_congr rfl;intro i _
    have d:=integral_countable (I i);simp [measureReal_def] at d;rw [d];exact (face_series (h i)).tsum_eq
  exact V ▸ a.hasSum
lemma sixth_order:Tendsto (fun x:ℝ=>(1-(x:ℂ))^6*resolvent (x:ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds 120):=by
  have H:Continuous (fun x:ℝ=>numerator (x:ℂ)):=by unfold numerator;fun_prop
  have A:=H.continuousWithinAt (s:=Set.Iio 1) (x:=1)
  change Tendsto _ _ (nhds (numerator (↑(1:ℝ):ℂ))) at A
  have y:numerator (↑(1:ℝ):ℂ)=120:=by norm_num [numerator]
  rw [y] at A;apply A.congr';filter_upwards [self_mem_nhdsWithin] with x hx
  have ne:1-(x:ℂ)≠0:=sub_ne_zero.mpr (fun e=>hx.ne (Complex.ofReal_inj.mp e.symm))
  unfold resolvent;field_simp
#print axioms face_series
#print axioms count_integral
end
end LQG.SpinFoam.Melon
