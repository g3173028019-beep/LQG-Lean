import LQG.Continuum.HanTransferRows
import LQG.Continuum.HanTimeProductMeasure
/-! The transfer matrix is an integral over actual unconstrained
one-layer SL₂(C) Haar frames. Every entry is absolutely integrable by
the physical two-slice Gram theorem. Summing the finite seam indices
reproduces the signed microscopic partition on *any* finite clock
(including odd cycles), not just a compact-regulated toy. -/
noncomputable section
open Complex Finset Matrix MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
variable {S:Type*}[Fintype S][AddCommGroup S]
def transferMatrix (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false)):Matrix (Fin F.size) (Fin F.size) ℂ:=
 fun i j=>∫x,oneRow D F i j x ∂siteMeasure S
theorem row_real_reverse (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(i j:Fin F.size)(x:Layer S):
 oneRow D F i j (mirror x)=conj (oneRow D F j i x):=by
  simp only [oneRow,spatial_mirror,mirror_involutive,map_mul,starRingEnd_self_apply]
  rw [show conj (spatial D A l g x)=spatial D A l g x from spatial_real ..];ring
theorem transfer_hermitian (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):(transferMatrix D F).IsHermitian:=by
  apply Matrix.ext;intro i j
  change conj (∫x,oneRow D F j i x ∂siteMeasure S)=∫x,oneRow D F i j x ∂siteMeasure S
  rw [←integral_conj];simp_rw [←row_real_reverse]
  have H:=mirror_law (S:=S)
  have C:Continuous (oneRow D F i j):=((spatial_cont D A l g).mul (F.row i).continuous).mul (continuous_conj.comp ((F.row j).continuous.comp mirror_cont))
  exact (integral_map H.measurable.aemeasurable C.aestronglyMeasurable).symm.trans (by rw [H.map_eq])
variable {T:Type*}[Fintype T][AddCommGroup T][DecidableEq T]
theorem loop_channels (D:Fin 3→S)(e:T){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(x:T→Layer S):
 fullModel (directions D e) A l g (flattenTime x)=∑b:T→Fin F.size,∏t:T,oneRow D F (b t) (b (t-e)) (x t):=by
  classical
  rw [orbit_action]
  change (∏t:T,(spatial D A l g (x t)*bond D A l g (x t) (x (t+e))))=_
  simp_rw [physical_bond_sum D F,Finset.mul_sum];rw [Fintype.prod_sum]
  apply sum_congr rfl;intro b _
  have E:(∏t:T,conj (F.row (b t) (mirror (x (t+e)))))=∏t:T,conj (F.row (b (t-e)) (mirror (x t))):=by
    apply Fintype.prod_equiv (Equiv.addRight e);intro t;simp
  simp only [oneRow,Finset.prod_mul_distrib,E];ring
theorem trace_network (D:Fin 3→S)(e:T){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 (∫Z,fullModel (directions D e) A l g Z ∂siteMeasure (S×T))=∑b:T→Fin F.size,∏t:T,transferMatrix D F (b t) (b (t-e)):=by
  classical
  letI : SigmaFinite (siteMeasure S):=by unfold siteMeasure;infer_instance
  have H:=flatten_law (S:=S) (T:=T)
  rw [←H.map_eq,integral_map H.measurable.aemeasurable (full_cont (directions D e) A l g).aestronglyMeasurable]
  simp_rw [loop_channels D e F]
  have I(b:T→Fin F.size):Integrable (fun x:T→Layer S=>∏t:T,oneRow D F (b t) (b (t-e)) (x t)) (Measure.pi (fun _:T=>siteMeasure S)):=
    Integrable.fintype_prod (fun t=>physical_rows_L1 D ha p g F (b t) (b (t-e)))
  rw [integral_finsetSum _ (fun b _=>I b)]
  apply sum_congr rfl;intro b _;exact integral_fintype_prod_eq_prod (fun t=>oneRow D F (b t) (b (t-e)))
#print axioms transfer_hermitian
#print axioms trace_network
end LQG.Continuum.HanReflect
