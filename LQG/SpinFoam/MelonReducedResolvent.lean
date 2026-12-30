import LQG.SpinFoam.MelonFaceResolvent
/-! Reduced closed-face spin sum after the actual Schur contractions.
At a single, fully aligned return the exact cubic dimension weight
has fourth-order singularity and coefficient six, not 120. -/
namespace LQG.SpinFoam.Melon
open Complex Finset Filter MeasureTheory
open scoped Topology
noncomputable section
def kernel(z:ℂ):ℂ:=(1+4*z+z^2)/(1-z)^4
lemma cubed_kernel {z:ℂ}(h:‖z‖<1):HasSum (fun n:ℕ=>((n:ℂ)+1)^3*z^n) (kernel z):=by
  have D(k:ℕ):=hasSum_pow_mul_geometric_of_norm_lt_one k h
  have H:=(((D 3).add ((D 2).mul_left 3)).add ((D 1).mul_left 3)).add (D 0)
  have hz:1-z≠0:=sub_ne_zero.mpr (fun e=>by rw [←e,norm_one] at h;exact h.false)
  convert H using 1
  · ext n;ring
  · unfold kernel;norm_num [sum_range_succ,Nat.stirlingSecond,Nat.factorial];field_simp [hz];ring
lemma cube_family{F:Type*}[Fintype F](z:F→ℂ)(h:∀i,‖z i‖<1):
    HasSum (fun n:F→ℕ=>∏i,((n i:ℂ)+1)^3*z i^n i) (∏i,kernel (z i)):=by
  classical
  let f:=fun i:F=>fun n:ℕ=>((n:ℂ)+1)^3*z i^n
  have I(i:F):Integrable (f i) Measure.count:=by rw [integrable_count_iff];exact (cubed_kernel (h i)).summable.norm
  have eq:Measure.pi (fun _:F=>(Measure.count:Measure ℕ))=Measure.count:=Measure.ext_of_singleton fun _=>by simp
  have J:=Integrable.fintype_prod (μ:=fun _:F=>(Measure.count:Measure ℕ)) I
  rw [eq] at J;have jp:=integral_countable J;simp [measureReal_def] at jp
  have V:(∑'n:F→ℕ,∏i,f i (n i))=∏i,kernel (z i):=by
    rw [←jp,←eq,integral_fintype_prod_eq_prod];apply prod_congr rfl;intro i _
    have f₀:=integral_countable (I i);simp [measureReal_def] at f₀;rw [f₀];exact (cubed_kernel (h i)).tsum_eq
  exact V ▸ (summable_norm_iff.mp (integrable_count_iff.mp J)).hasSum
lemma physical_pole:Tendsto (fun q:ℝ=>(1-(q:ℂ))^4*kernel (q:ℂ)) (𝓝[Set.Iio 1] 1) (𝓝 6):=by
  have H:Continuous (fun q:ℝ=>(1:ℂ)+4*q+(q:ℂ)^2):=by fun_prop
  have a:=H.continuousWithinAt (s:=Set.Iio 1) (x:=1)
  change Tendsto _ _ (𝓝 ((1:ℂ)+4*(↑(1:ℝ):ℂ)+(↑(1:ℝ):ℂ)^2)) at a
  norm_num at a;apply a.congr';filter_upwards [self_mem_nhdsWithin] with q hq
  have ne:1-(q:ℂ)≠0:=sub_ne_zero.mpr (fun e=>hq.ne (Complex.ofReal_inj.mp e.symm))
  unfold kernel;field_simp
#print axioms cube_family
#print axioms physical_pole
end
end LQG.SpinFoam.Melon
