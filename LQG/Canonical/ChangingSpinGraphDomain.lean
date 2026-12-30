import LQG.Canonical.ChangingSpinVirial
import Mathlib.Analysis.InnerProductSpace.LinearPMap
/-! The closure of the finite graph-changing Hamiltonian matrix is a
single-valued closed densely based operator. Nonreal homogeneous
equations have only the zero solution by symmetry. No boundary
extension or inverse is assumed in forming this graph. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace LinearPMap
def coreMap(g:ℝ):(Word→₀ℂ)→ₗ[ℂ]H×H:=synth.prod (vertex g)
def G(g:ℝ):Submodule ℂ (H×H):=(coreMap g).range.topologicalClosure
theorem G_spec(g:ℝ)(p:H×H):p∈G g ↔ p∈closure (graph g):=by
  change p∈((coreMap g).range.topologicalClosure:Set (H×H))↔_
  rw [Submodule.topologicalClosure_coe];rfl
theorem closed_row(g:ℝ){x y:H}(h:(x,y)∈G g)(p:Word):y p=inner ℂ (column g p) x:=by
  rw [←ket_eval p]
  apply CoreClosure.row (graph g) (ket p) (column g p) _ (x,y) ((G_spec g _).mp h)
  rintro _ ⟨f,rfl⟩
  simpa only [finite_ket,finite_vertex] using (core_sym g (Finsupp.single p 1) f).symm
theorem single_valued(g:ℝ)(p:H×H)(h:p∈G g)(hp:p.1=0):p.2=0:=by
  rcases p with ⟨x,y⟩;change x=0 at hp;subst x
  apply lp.ext;funext i;change y i=0;rw [closed_row g h,inner_zero_right]
def Hclosed(g:ℝ):H→ₗ.[ℂ]H:=(G g).toLinearPMap
theorem actual_graph(g:ℝ):(Hclosed g).graph=G g:=Submodule.toLinearPMap_graph_eq _ (single_valued g)
theorem self_pair(g:ℝ){x y:H}(h:(x,y)∈G g):inner ℂ y x=inner ℂ x y:=by
  apply CoreClosure.same_pair (graph g) _ (x,y) ((G_spec g _).mp h)
  rintro _ ⟨f,rfl⟩;exact core_sym g f f
theorem nonreal_kernel(g:ℝ){z:ℂ}(hz:z.im≠0){x:H}(h:(x,z •x)∈G g):x=0:=by
  by_contra nx
  have e:=self_pair g h
  rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K] at e
  have hi:(Complex.ofReal ‖x‖)^2≠0:=by exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nx))
  have c:starRingEnd ℂ z=z:=mul_right_cancel₀ hi e
  have im:=congrArg Complex.im c
  simp only [Complex.conj_im] at im;exact hz (by linarith)
#print axioms actual_graph
#print axioms closed_row
#print axioms nonreal_kernel
end
end LQG.Canonical.ChangingSpinTree
