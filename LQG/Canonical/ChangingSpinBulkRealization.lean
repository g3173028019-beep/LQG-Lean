import LQG.Canonical.ChangingSpinFormRealization
import LQG.Canonical.ChangingSpinInteriorLaw
/-! Standard complex/real specialization of the quantitative bulk law.
Orders of limits need not be prescribed: arbitrary spin and remaining
finite-cut sequences both tending to infinity are allowed. Mathlib
source-only until the pinned dependencies are restored. -/
namespace LQG.Canonical.ChangingSpinTree.FormRealization
noncomputable section
open Filter Topology BulkSpin HilbertCavity
open scoped Topology
private theorem embed_magnitude(r:ℝ)(h:0≤r):magn.norm (L.f r)=r:=by
  change ‖(r:ℂ)‖=r;simp [Real.norm_eq_abs,abs_of_nonneg h]
theorem high_forward(g v:ℝ)(vp:0<v)(small:4*v≤1)(T n:ℕ→ℕ)
    (t:Tendsto T atTop atTop)(s:Tendsto n atTop atTop):
    Tendsto (fun i=>greenScaled L roots (T i) g g (v⁻¹-v) (n i) (T i)) atTop (𝓝 (-(Complex.I*v))):=by
  apply Metric.tendsto_nhds.mpr;intro ε epos
  obtain ⟨k,T₀,h⟩:=forward_law L magn roots embed_magnitude norm_value root_arch g |g| v
    ⟨neg_abs_le g,le_abs_self g⟩ vp small ε epos
  filter_upwards [(tendsto_atTop.1 t) T₀,(tendsto_atTop.1 s) k] with i ti ni
  simpa only [Nat.sub_add_cancel ni,dist_eq_norm] using h (T i) ti (n i-k)
theorem high_interior(g v:ℝ)(vp:0<v)(small:4*v≤1)(i n:ℕ→ℕ)
    (t:Tendsto i atTop atTop)(s:Tendsto n atTop atTop):
    Tendsto (fun j=>actualRay L roots g g (v⁻¹-v) (i j) (n j)) atTop
      (𝓝 (-(Complex.I*((2*v/(2+v^2):ℝ):ℂ)))):=by
  apply Metric.tendsto_nhds.mpr;intro ε epos
  obtain ⟨k,i₀,h⟩:=full_word_law L magn roots embed_magnitude norm_value root_arch g |g| v
    ⟨neg_abs_le g,le_abs_self g⟩ vp small ε epos
  filter_upwards [(tendsto_atTop.1 t) i₀,(tendsto_atTop.1 s) k] with j ji jn
  simpa only [Nat.sub_add_cancel jn,dist_eq_norm,interior,branch,div_eq_mul_inv] using h (i j) ji (n j-k)
theorem physical_bulk_inequality(v:ℝ)(h:0<v):
    ‖interior L v‖<‖branch L v‖:=not_forward L magn embed_magnitude v h
#print axioms high_forward
#print axioms high_interior
end
end LQG.Canonical.ChangingSpinTree.FormRealization
