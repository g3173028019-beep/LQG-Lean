import LQG.Kinematics.SpinNetworkHaar
import LQG.Kinematics.GaussProjector

/-! Endpoint contractions for normalized Haar/Gauss averaging on a finite
oriented graph. Each finite-graph spin state factors into one tensor of
invariant coefficients at every vertex, including self-loops. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix
variable {V E : Type*} [Fintype E] [Fintype V]
attribute [local instance] Classical.decEq
abbrev Indices (n : E → ℕ) := (e : E) → I (n e) × I (n e)

def net (n : E → ℕ) (p : Indices n) : C(E → SU2,ℂ) where
  toFun a := ∏ e, D (n e) (a e) (p e).1 (p e).2
  continuous_toFun := continuous_finsetProd _ fun e _ =>
    (((Dc (n e)).comp (continuous_apply e)).matrix_elem (p e).1 (p e).2)

theorem Dinv (n : ℕ) (g : SU2) : D n g⁻¹ = (D n g)ᴴ := by
  unfold D; rw [map_inv]; rfl

variable (Γ : Graph V E) (n : E → ℕ)

private theorem one_link (p : Indices n) (e : E) (g : V → SU2) (a : E → SU2) :
    D (n e) (Γ.gauge g a e) (p e).1 (p e).2 =
    ∑ q : I (n e) × I (n e),
      (D (n e) (g (Γ.source e)) (p e).1 q.1 * star (D (n e) (g (Γ.target e)) (p e).2 q.2)) *
      D (n e) (a e) q.1 q.2 := by
  rw [gauge,Dmul,Dmul,Dinv,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply]; ring

def edgeWeight (p q : Indices n) (g : V → SU2) (e : E) : ℂ :=
  D (n e) (g (Γ.source e)) (p e).1 (q e).1 *
  star (D (n e) (g (Γ.target e)) (p e).2 (q e).2)

theorem expand (p : Indices n) (a : E → SU2) (g : V → SU2) :
    net n p (Γ.gauge g a) = ∑ q : Indices n, (∏ e, edgeWeight Γ n p q g e) * net n q a := by
  change (∏ e, D _ (Γ.gauge g a e) (p e).1 (p e).2) = _
  simp_rw [one_link Γ n p]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib]; rfl

variable [DecidableEq V]

/-- The vertex tensor entry before averaging: outgoing magnetic indices
transform in D^j, incoming ones in the complex-conjugate representation. -/
def vertexKernel (p q : Indices n) (v : V) (u : SU2) : ℂ :=
  (∏ e, if Γ.source e = v then D (n e) u (p e).1 (q e).1 else 1) *
  (∏ e, if Γ.target e = v then star (D (n e) u (p e).2 (q e).2) else 1)

theorem vertex_continuous (p q : Indices n) (v : V) : Continuous (vertexKernel Γ n p q v) := by
  unfold vertexKernel
  apply Continuous.mul <;> apply continuous_finsetProd <;> intro e _
  · split_ifs
    · exact (Dc (n e)).matrix_elem _ _
    · exact continuous_const
  · split_ifs
    · exact ((Dc (n e)).matrix_elem _ _).star
    · exact continuous_const

theorem vertex_factors (p q : Indices n) (g : V → SU2) :
    (∏ e, edgeWeight Γ n p q g e) = ∏ v, vertexKernel Γ n p q v (g v) := by
  unfold edgeWeight vertexKernel
  simp only [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]; simp
  · rw [Finset.prod_comm]; simp

/-- The actual normalized vertex intertwiner coefficient, not a freely
postulated spin-network tensor. -/
def vertexProjectorEntry (p q : Indices n) (v : V) : ℂ :=
  ∫ u, vertexKernel Γ n p q v u ∂H

/-- An independently Haar-averaged holonomy tensor contracts one vertex
intertwiner per vertex against all magnetic labels on the graph edges. -/
theorem gauss_network (p : Indices n) (a : E → SU2) :
    Γ.gaussMean (net n p) a =
    ∑ q : Indices n, (∏ v, vertexProjectorEntry Γ n p q v) * net n q a := by
  change (∫ g, net n p (Γ.gauge g a) ∂graphHaar V) = _
  simp_rw [expand Γ n p,vertex_factors Γ n]
  let F (q : Indices n) (g : V → SU2) := (∏ v, vertexKernel Γ n p q v (g v)) * net n q a
  have hc (q : Indices n) : Continuous (F q) :=
    (continuous_finsetProd _ (fun v _ => (vertex_continuous Γ n p q v).comp (continuous_apply v))).mul continuous_const
  rw [integral_finsetSum (f := F) Finset.univ (fun q _ => (hc q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl; intro q _
  unfold F
  rw [integral_mul_const]
  congr 1
  exact integral_fintype_prod_eq_prod (vertexKernel Γ n p q)

#print axioms expand
#print axioms gauss_network
end LQG.Kinematics.Graph.Spin
