import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Endpoint-typed finite paths in a directed graph with labelled parallel edges.
Convention: the edge variable transforms as g(source) h g(target)⁻¹, with
paths written left to right. Directed edges, formally reversed edges, and loop
retracing are distinct at the level of syntax. The identities below are about
the induced holonomy, not equality of raw paths. -/
namespace LQG.Kinematics
universe u v w
structure Graph (V : Type u) (E : Type v) where
  source : E → V
  target : E → V

namespace Graph
variable {V : Type u} {E : Type v} (Γ : Graph V E)

inductive Step : V → V → Type (max u v)
  | fwd (e : E) : Step (Γ.source e) (Γ.target e)
  | bwd (e : E) : Step (Γ.target e) (Γ.source e)

inductive Walk : V → V → Type (max u v)
  | nil (x : V) : Walk x x
  | cons {x y z : V} : Γ.Step x y → Walk y z → Walk x z

variable {Γ} {G : Type w} [Group G]
def Step.rev {x y} : Γ.Step x y → Γ.Step y x
  | .fwd e => .bwd e
  | .bwd e => .fwd e

def Step.eval (A : E → G) {x y} : Γ.Step x y → G
  | .fwd e => A e
  | .bwd e => (A e)⁻¹

theorem Step.eval_rev (A : E → G) {x y} (s : Γ.Step x y) :
    s.rev.eval A = (s.eval A)⁻¹ := by cases s <;> simp [Step.eval, Step.rev]

def Walk.single {x y} (s : Γ.Step x y) : Γ.Walk x y := .cons s (.nil y)

def Walk.append {x y z} (p : Γ.Walk x y) (q : Γ.Walk y z) : Γ.Walk x z :=
  match p with
  | .nil _ => q
  | .cons s r => .cons s (r.append q)

def Walk.rev {x y} : Γ.Walk x y → Γ.Walk y x
  | .nil x => .nil x
  | .cons s r => r.rev.append (.single s.rev)

def Walk.eval (A : E → G) {x y} : Γ.Walk x y → G
  | .nil _ => 1
  | .cons s r => s.eval A * r.eval A

theorem Walk.eval_single (A : E → G) {x y} (s : Γ.Step x y) :
    (Walk.single s).eval A = s.eval A := by simp [Walk.single, Walk.eval]

theorem Walk.eval_append (A : E → G) {x y z} (p : Γ.Walk x y) (q : Γ.Walk y z) :
    (p.append q).eval A = p.eval A * q.eval A := by
  induction p with
  | nil => simp [Walk.append, Walk.eval]
  | cons s r ih => simp [Walk.append, Walk.eval, ih, mul_assoc]

theorem Walk.eval_rev (A : E → G) {x y} (p : Γ.Walk x y) :
    p.rev.eval A = (p.eval A)⁻¹ := by
  induction p with
  | nil => simp [Walk.rev, Walk.eval]
  | cons s r ih =>
    rw [Walk.rev, eval_append, ih, eval_single, Step.eval_rev, Walk.eval, mul_inv_rev]

theorem Walk.retrace (A : E → G) {x y} (p : Γ.Walk x y) :
    (p.append p.rev).eval A = 1 := by rw [eval_append, eval_rev, mul_inv_cancel]

def gauge (Γ : Graph V E) (g : V → G) (A : E → G) (e : E) : G :=
  g (Γ.source e) * A e * (g (Γ.target e))⁻¹

theorem Step.eval_gauge (g : V → G) (A : E → G) {x y} (s : Γ.Step x y) :
    s.eval (Γ.gauge g A) = g x * s.eval A * (g y)⁻¹ := by
  cases s <;> simp [Step.eval, gauge, mul_assoc]

theorem Walk.eval_gauge (g : V → G) (A : E → G) {x y} (p : Γ.Walk x y) :
    p.eval (Γ.gauge g A) = g x * p.eval A * (g y)⁻¹ := by
  induction p with
  | nil => simp [Walk.eval]
  | cons s r ih => simp [Walk.eval, Step.eval_gauge, ih, mul_assoc]

/-- A path substitution replaces a coarse edge by a path in a fine graph.
No injectivity/disjointness is required for algebraic consistency. These are
separate requirements when deducing Haar consistency. -/
structure Substitution {V' : Type*} {E' : Type*} (Γ : Graph V E) (Δ : Graph V' E') where
  vertex : V → V'
  edge : (e : E) → Δ.Walk (vertex (Γ.source e)) (vertex (Γ.target e))

namespace Substitution
variable {V' E' : Type*} {Δ : Graph V' E'} (F : Substitution Γ Δ)
def onStep {x y} : Γ.Step x y → Δ.Walk (F.vertex x) (F.vertex y)
  | .fwd e => F.edge e
  | .bwd e => (F.edge e).rev

def onWalk {x y} : Γ.Walk x y → Δ.Walk (F.vertex x) (F.vertex y)
  | .nil x => .nil (F.vertex x)
  | .cons s q => (F.onStep s).append (onWalk q)

def project (A : E' → G) (e : E) : G := (F.edge e).eval A

theorem eval_onStep (A : E' → G) {x y} (s : Γ.Step x y) :
    (F.onStep s).eval A = s.eval (F.project A) := by
  cases s <;> simp [onStep, project, Step.eval, Walk.eval_rev]

theorem eval_onWalk (A : E' → G) {x y} (p : Γ.Walk x y) :
    (F.onWalk p).eval A = p.eval (F.project A) := by
  induction p with
  | nil => rfl
  | cons s r ih => rw [onWalk, Walk.eval_append, F.eval_onStep, ih, Walk.eval]

theorem project_gauge (g : V' → G) (A : E' → G) :
    F.project (Δ.gauge g A) = Γ.gauge (g ∘ F.vertex) (F.project A) := by
  funext e
  exact (F.edge e).eval_gauge g A

def thenSub {V'' E'' : Type*} {Θ : Graph V'' E''} (H : Substitution Δ Θ) :
    Substitution Γ Θ where
  vertex := H.vertex ∘ F.vertex
  edge e := H.onWalk (F.edge e)

theorem project_comp {V'' E'' : Type*} {Θ : Graph V'' E''}
    (H : Substitution Δ Θ) (A : E'' → G) :
    (F.thenSub H).project A = F.project (H.project A) := by
  funext e
  exact H.eval_onWalk A (F.edge e)

end Substitution

/-- The physical compact matrix group, not an abelian/discrete proxy. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Fundamental Wilson trace on a based loop. -/
noncomputable def wilson {x : V} (p : Γ.Walk x x) (A : E → SU2) : ℂ :=
  (p.eval A).val.trace

theorem wilson_gauge {x : V} (p : Γ.Walk x x) (A : E → SU2) (g : V → SU2) :
    wilson p (Γ.gauge g A) = wilson p A := by
  rw [wilson, Walk.eval_gauge, wilson]
  change Matrix.trace (((g x).val * (p.eval A).val) * ((g x)⁻¹).val) = _
  rw [Matrix.trace_mul_comm]
  rw [← mul_assoc]
  have h : ((g x)⁻¹).val * (g x).val = 1 := congrArg Subtype.val (inv_mul_cancel (g x))
  simp [h]

#print axioms Walk.eval_gauge
#print axioms Walk.retrace
#print axioms Substitution.eval_onWalk
#print axioms Substitution.project_comp
#print axioms wilson_gauge
end Graph
end LQG.Kinematics
