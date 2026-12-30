import LQG.Geometry.VertexGaugeGeometry
import LQG.Kinematics.MagneticProjection

namespace LQG.Geometry.GraphVertexFlags
noncomputable section
open Matrix Finset MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.OrientedVertex
open LQG.Geometry.VertexGaugeGeometry
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)

def node : E ⊕ E → V := Sum.elim Γ.source Γ.target
abbrev Flag (v:V) := {f:E⊕E // node Γ f=v}
def flagSpin : E⊕E→ℕ := Sum.elim n n
def flagIn : E⊕E→Bool := Sum.elim (fun _=>false) (fun _=>true)
def mag (p:Indices n) (f:E⊕E) : Fin (flagSpin n f+1) :=
  match f with | .inl e=> (p e).1 | .inr e=>(p e).2

def labels (v:V) (f:Flag Γ v) : ℕ := flagSpin n f.val
def incoming (v:V) (f:Flag Γ v) : Bool := flagIn f.val
abbrev LocalBasis (v:V) := SpinBasis (labels Γ n v)
def restrict (p:Indices n) (v:V) : LocalBasis Γ n v := fun (f:Flag Γ v)=>mag n p f.val

def assemble (p:∀ v:V,LocalBasis Γ n v) : Indices n :=
  fun e=>(p (Γ.source e) ⟨.inl e,rfl⟩,p (Γ.target e) ⟨.inr e,rfl⟩)

/-- Exact graph-endpoint decomposition, including loops and parallel edges.
 One graph label corresponds to one magnetic product basis at each vertex. -/
def splitBasis : Indices n ≃ (∀ v:V,LocalBasis Γ n v) where
  toFun := restrict Γ n
  invFun := assemble Γ n
  left_inv p := by funext e; rfl
  right_inv p := by
    funext v f
    obtain ⟨f,hf⟩ := f
    cases f with
    | inl e =>
      change Γ.source e=v at hf
      subst v
      rfl
    | inr e =>
      change Γ.target e=v at hf
      subst v
      rfl

/-- The actual holonomy transformation vertex coefficient is the local
 tensor action, with outgoing D and incoming conjugate D. -/
theorem kernel_exact (p q:Indices n) (v:V) (g:SU2) :
    vertexKernel Γ n p q v g = orientNet (labels Γ n v) (incoming Γ v) g (restrict Γ n p v) (restrict Γ n q v) := by
  let F (f:E⊕E) := atEnd (flagSpin n f) (flagIn f) g (mag n p f) (mag n q f)
  change _ = ∏ f:Flag Γ v,F f.val
  rw [←Finset.prod_subtype (univ.filter (fun f:E⊕E=>node Γ f=v)) (by simp) F,
      Finset.prod_filter,Fintype.prod_sum_type]
  simp [vertexKernel,F,node,flagSpin,flagIn,mag,atEnd,D,Lightlike.SU2.spinRep_apply,Matrix.map_apply,Complex.star_def]

theorem vertex_entry_exact (p q:Indices n) (v:V) :
    vertexProjectorEntry Γ n p q v =
      endProjector (labels Γ n v) (incoming Γ v) (restrict Γ n p v) (restrict Γ n q v) := by
  unfold vertexProjectorEntry endProjector
  simp_rw [kernel_exact]

theorem vertex_factorization_actual (p q:Indices n) (g:V→SU2) :
    magneticAction Γ n g p q=∏ v,orientNet (labels Γ n v) (incoming Γ v) (g v) (restrict Γ n p v) (restrict Γ n q v) := by
  change (∏ e,edgeWeight Γ n p q g e)=_
  rw [vertex_factors]
  apply prod_congr rfl
  intro v _
  exact kernel_exact Γ n p q v (g v)

theorem graph_projector_actual (p q:Indices n) :
    magneticProjector Γ n p q=∏ v,endProjector (labels Γ n v) (incoming Γ v) (restrict Γ n p v) (restrict Γ n q v) := by
  change (∫ g,magneticAction Γ n g p q ∂graphHaar V)=_
  simp_rw [vertex_factorization_actual]
  exact integral_fintype_prod_eq_prod (fun v g=>orientNet (labels Γ n v) (incoming Γ v) g (restrict Γ n p v) (restrict Γ n q v))

#print axioms splitBasis
#print axioms kernel_exact
#print axioms vertex_factorization_actual
#print axioms graph_projector_actual
end
end LQG.Geometry.GraphVertexFlags
