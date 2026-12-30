import LQG.Canonical.ChangingSpinBulkRealization
import LQG.Canonical.ChangingSpinAllHistoryLaw
/-! Ordinary complex specialization of the uniform all-history Green
law. Mathlib-dependent realization, to be checked once the pinned
dependency cache is available. The core all-history estimates themselves
are checked independently. -/
namespace LQG.Canonical.ChangingSpinTree.FormRealization
noncomputable section
open Filter Topology BulkSpin OrderedTrace WordWard HilbertCavity
open scoped Topology
def complexAdj:Adj L magn where
  c:=starRingEnd ℂ
  zero:=map_zero _
  one:=map_one _
  add:=map_add _
  sub:=map_sub _
  mul:=map_mul _
  re:=Complex.conj_ofReal
  imaginary:=Complex.conj_I
  sq:=by
    intro w
    change (starRingEnd ℂ) w * w = (‖w‖^2:ℝ)
    rw [mul_comm,Complex.ofReal_pow]
    exact Complex.mul_conj' w
  iso:=Complex.norm_conj

theorem high_ordered(g v:ℝ)(vp:0<v)(small:4*v≤1)(σ:ℕ→ℕ→Bool)(i n:ℕ→ℕ)
    (t:Tendsto (fun j=>tipAt (σ j) (i j)) atTop atTop)(s:Tendsto n atTop atTop):
    Tendsto (fun j=>full L roots g g (v⁻¹-v) (σ j) (i j) (n j)) atTop
      (𝓝 (-(Complex.I*((2*v/(2+v^2):ℝ):ℂ)))):=by
  have embed(r:ℝ)(hr:0≤r):magn.norm (L.f r)=r:=by
    change ‖(r:ℂ)‖=r;simp [Real.norm_eq_abs,abs_of_nonneg hr]
  apply Metric.tendsto_nhds.mpr;intro ε epos
  obtain ⟨k,T₀,h⟩:=all_history_law L magn roots complexAdj embed norm_value root_arch g |g| v
    ⟨neg_abs_le g,le_abs_self g⟩ vp small ε epos
  filter_upwards [(tendsto_atTop.1 t) T₀,(tendsto_atTop.1 s) (2*k)] with j jt jn
  simpa only [Nat.sub_add_cancel jn,dist_eq_norm,interior,branch,div_eq_mul_inv] using
    h (σ j) (i j) jt (n j-2*k)
#print axioms high_ordered
end
end LQG.Canonical.ChangingSpinTree.FormRealization
