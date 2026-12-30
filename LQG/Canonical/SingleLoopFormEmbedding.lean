import LQG.Canonical.SingleLoopFormGraph
import Mathlib.Analysis.Normed.Operator.Compact.Basic
/-! The completed graph norm projects compactly and densely into the
actual one-loop Hilbert sector. Conversely every finite form-energy
Haar class state occurs in the graph, with unique outputs. -/
namespace LQG.Canonical.SingleLoop.FormGraph
noncomputable section
open FullForm LQG.Kinematics Filter Topology Set Metric
def pack(u:ℕ→ℂ)(h:sqsum u):K:=b.repr.symm (⟨u,(l2_iff u).mpr h⟩:lp (fun _:ℕ=>ℂ) 2)
theorem pack_coeff(u:ℕ→ℂ)(h:sqsum u)(n:ℕ):b.repr (pack u h) n=u n:=by
  rw [pack,b.repr.apply_symm_apply];rfl
def assemble(x y z:K):ambient:=WithLp.toLp 2 (x,WithLp.toLp 2 (y,z))
theorem exists_of_finite (β:ℝ)(x:K)(h:Summable (q β (wave x))):
    ∃z:space β,incl β z=x:=by
  have hr:sqsum (R β (wave x)):=Summable.of_nonneg_of_le (fun n=>sq_nonneg _)
    (fun n=>by unfold q;linarith [sq_nonneg ‖imagPart (wave x) n‖]) h
  have hi:sqsum (imagPart (wave x)):=Summable.of_nonneg_of_le (fun n=>sq_nonneg _)
    (fun n=>by unfold q;linarith [sq_nonneg ‖R β (wave x) n‖]) h
  let u:=pack _ hr
  let v:=pack _ hi
  have mem:assemble x u v∈space β:=by
    apply (spec β _).mpr;exact ⟨pack_coeff _ hr,pack_coeff _ hi⟩
  exact ⟨⟨_,mem⟩,rfl⟩
theorem summable_of_graph(β:ℝ)(z:space β):Summable (q β (wave (incl β z))):=by
  obtain ⟨hr,hi⟩:=(spec β z).mp z.property
  have a:sqsum (b.repr (second (z:ambient))):=by
    simpa only [sqsum,HilbertBasis.repr_apply_apply] using (b.hasSum_norm_inner_sq (second (z:ambient))).summable
  have c:sqsum (b.repr (third (z:ambient))):=by
    simpa only [sqsum,HilbertBasis.repr_apply_apply] using (b.hasSum_norm_inner_sq (third (z:ambient))).summable
  change Summable (fun n=>‖R β (wave (first (z:ambient))) n‖^2+‖imagPart (wave (first (z:ambient))) n‖^2)
  simpa only [←hr,←hi] using a.add c
theorem range_eq(β:ℝ):LinearMap.range (incl β).toLinearMap=(Diagonal.op b L).domain:=by
  ext x;constructor
  · rintro ⟨z,rfl⟩;exact (actual_domain β _).mp (summable_of_graph β z)
  · intro hx;exact exists_of_finite β x ((actual_domain β _).mpr hx)
theorem dense(β:ℝ):DenseRange (incl β):=by
  change Dense ((incl β).toLinearMap.range:Set K)
  rw [range_eq];exact Diagonal.dense_domain b L
theorem compact(β:ℝ):IsCompactOperator (incl β):=by
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  refine ⟨closedBall 0 1,closedBall_mem_nhds (0:space β) (by norm_num),level β 1 1,compact_level β 1 1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hz
  have normineq:‖incl β z‖≤‖z‖:=WithLp.norm_fst_le K (z:ambient)
  have hs:=summable_of_graph β z
  have d:=norm_eq β z
  have ne:energy β (wave (incl β z))≤1:=by
    nlinarith only [d,sq_nonneg ‖incl β z‖,(sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ)≤1)).mpr hz]
  exact ⟨normineq.trans hz,fun N=>(hs.sum_le_tsum (Finset.range N)
    (fun i _=>show 0≤q β (wave (incl β z)) i by unfold q;positivity)).trans ne⟩
#print axioms range_eq
#print axioms dense
#print axioms compact
end
end LQG.Canonical.SingleLoop.FormGraph
