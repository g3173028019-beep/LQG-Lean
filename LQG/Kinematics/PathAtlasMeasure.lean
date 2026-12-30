import LQG.Kinematics.RefinementCalculus
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! From a geometric *common graph refinement and word equality*, derive a
probability law on an arbitrarily large path-coordinate set, not an assumption
of Kolmogorov consistency. The conclusion concerns the cylinder/product
sigma-algebra. Existence of finite graph decompositions for any particular
analytic or semianalytic path category is not assumed automatic. -/
noncomputable section
namespace LQG.Kinematics.Graph.Refine
open MeasureTheory

/-- A noncommuting holonomy word in the independent link variables of a
finite graph coordinate block. Repeats, shared links, and inverses are allowed. -/
inductive Word : Block → Type
  | link : Word .edge
  | trivial (b : Block) : Word b
  | left {a b : Block} : Word a → Word (.pair a b)
  | right {a b : Block} : Word b → Word (.pair a b)
  | inv {a : Block} : Word a → Word a
  | mul {a : Block} : Word a → Word a → Word a

namespace Word
def eval {b : Block} : Word b → b.Config → SU2
  | .link => id
  | .trivial _ => fun _ => 1
  | .left w => fun a => w.eval a.1
  | .right w => fun a => w.eval a.2
  | .inv w => fun a => (w.eval a)⁻¹
  | .mul u v => fun a => u.eval a * v.eval a

theorem measurable {b : Block} (w : Word b) : Measurable w.eval := by
  induction w with
  | link => exact measurable_id
  | trivial => exact measurable_const
  | left w h => exact h.comp measurable_fst
  | right w h => exact h.comp measurable_snd
  | inv w h => exact h.inv
  | mul u v hu hv => exact hu.mul hv
end Word

structure Chart (T : Type*) where
  edges : Block
  path : T → Word edges

namespace Chart
def observe {T : Type*} (c : Chart T) (A : c.edges.Config) (t : T) : SU2 :=
  (c.path t).eval A

theorem meas {T : Type*} (c : Chart T) : Measurable c.observe :=
  measurable_pi_iff.mpr fun i => (c.path i).measurable

def law {T : Type*} (c : Chart T) : Measure (T → SU2) := c.edges.law.map c.observe
instance probability {T : Type*} (c : Chart T) : IsProbabilityMeasure c.law :=
  (Measure.isProbabilityMeasure_map_iff c.meas.aemeasurable).2 inferInstance

theorem maps {T : Type*} (c : Chart T) : MeasurePreserving c.observe c.edges.law c.law :=
  ⟨c.meas,rfl⟩

/-- A finite geometric common refinement witnessing equality of path words.
This hypothesis does not assert an equality between measures. -/
def Agrees {S T : Type*} (p : Chart S) (q : Chart T) (ι : S → T) : Prop :=
  ∃ b : Block, ∃ l : Move b p.edges, ∃ r : Move b q.edges,
    ∀ a s, p.observe (l.project a) s = q.observe (r.project a) (ι s)

theorem map_restrict {S T : Type*} {p : Chart S} {q : Chart T} {ι : S → T}
    (h : p.Agrees q ι) :
    p.law = q.law.map (fun f s => f (ι s)) := by
  obtain ⟨b,l,r,he⟩ := h
  let restrict (f : T → SU2) (s : S) := f (ι s)
  have mr : Measurable restrict := measurable_pi_iff.mpr fun s => measurable_pi_apply (ι s)
  have hp := p.maps.comp l.preserves
  have hq := (show MeasurePreserving restrict q.law (q.law.map restrict) from ⟨mr,rfl⟩).comp
    (q.maps.comp r.preserves)
  have eq : p.observe ∘ l.project = restrict ∘ (q.observe ∘ r.project) := by
    funext a s; exact he a s
  exact hp.map_eq.symm.trans ((congrArg (fun f => b.law.map f) eq).trans hq.map_eq)
end Chart

structure Atlas (Path : Type*) where
  chart : (J : Finset Path) → Chart J
  compatible : ∀ {I J : Finset Path} (h : J ⊆ I),
    (chart J).Agrees (chart I) (fun j => ⟨j.1,h j.2⟩)

namespace Atlas
variable {Path : Type*} (A : Atlas Path)

instance su2Completely : TopologicalSpace.IsCompletelyPseudoMetrizableSpace SU2 := by
  letI : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  exact IsClosed.isCompletelyPseudoMetrizableSpace (s := (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))) Matrix.isClosed_specialUnitaryGroup

theorem family : IsProjectiveMeasureFamily (α := fun _ : Path => SU2) (fun J => (A.chart J).law) := by
  intro I J h
  exact Chart.map_restrict (A.compatible h)

def measure : Measure (Path → SU2) := projectiveLimit (α := fun _ : Path => SU2) (fun J => (A.chart J).law) A.family

instance probability : IsProbabilityMeasure A.measure := by
  unfold measure; infer_instance

theorem marginal (J : Finset Path) : MeasurePreserving J.restrict A.measure (A.chart J).law :=
  ⟨J.measurable_restrict, isProjectiveLimit_projectiveLimit A.family J⟩

theorem unique (μ : Measure (Path → SU2))
    (h : ∀ J : Finset Path, μ.map J.restrict = (A.chart J).law) : μ = A.measure :=
  IsProjectiveLimit.unique h (isProjectiveLimit_projectiveLimit A.family)

theorem finite_relation {J : Finset Path} {S : Set (J → SU2)} (hs : MeasurableSet S)
    (h : ∀ a, (A.chart J).observe a ∈ S) : ∀ᵐ z ∂A.measure, (fun j : J => z j.1) ∈ S := by
  have hall : ∀ᵐ z ∂(A.chart J).law, z ∈ S :=
    (ae_map_iff (A.chart J).meas.aemeasurable hs).2 (Filter.Eventually.of_forall h)
  exact (A.marginal J).quasiMeasurePreserving.tendsto_ae hall

#print axioms family
#print axioms marginal
#print axioms unique
#print axioms finite_relation
end Atlas
end LQG.Kinematics.Graph.Refine
