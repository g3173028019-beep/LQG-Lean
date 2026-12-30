import LQG.Kinematics.TreeGauge
import LQG.Kinematics.MatrixCoefficientDensity

/-! Exact integration after tree gauge fixing. The required Haar law is not
postulated from the orbit classification: it is proved by conditioning on all
tree edges and translating the remaining independent chord variables. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory
variable {V E : Type*} {Γ : Graph V E}

theorem Step.measurable_eval {x y : V} (s : Γ.Step x y) :
    Measurable (fun a : E → SU2 => s.eval a) := by
  cases s with
  | fwd e => exact measurable_pi_apply e
  | bwd e => exact (measurable_pi_apply e).inv

theorem Walk.measurable_eval {x y : V} (p : Γ.Walk x y) :
    Measurable (fun a : E → SU2 => p.eval a) := by
  induction p with
  | nil => exact measurable_const
  | cons s q ih => exact s.measurable_eval.mul ih

namespace RootedTree
variable {r : V} (T : RootedTree Γ r) [DecidablePred T.chosen]
abbrev TreeLinks := {e : E // T.chosen e}
abbrev Chords := {e : E // ¬T.chosen e}

def extendTree (u : T.TreeLinks → SU2) (e : E) : SU2 := if h : T.chosen e then u ⟨e,h⟩ else 1
def inflate (c : T.Chords → SU2) (e : E) : SU2 := if h : T.chosen e then 1 else c ⟨e,h⟩

private theorem extend_meas : Measurable T.extendTree := by
  apply measurable_pi_iff.mpr; intro e
  by_cases h : T.chosen e
  · simpa only [extendTree,dite_eq_left h] using (measurable_pi_apply (⟨e,h⟩ : T.TreeLinks) :
      Measurable (fun a : T.TreeLinks → SU2 => a ⟨e,h⟩))
  · simp only [extendTree,dite_eq_right h]; exact measurable_const

private theorem inflate_meas : Measurable T.inflate := by
  apply measurable_pi_iff.mpr; intro e
  by_cases h : T.chosen e
  · simp only [inflate,dite_eq_left h]; exact measurable_const
  · simpa only [inflate,dite_eq_right h] using (measurable_pi_apply (⟨e,h⟩ : T.Chords) :
      Measurable (fun a : T.Chords → SU2 => a ⟨e,h⟩))

def chords (A : E → SU2) (e : T.Chords) : SU2 := T.fix A e

theorem inflate_chords (A : E → SU2) : T.inflate (T.chords A) = T.fix A := by
  funext e
  by_cases h : T.chosen e
  · simp [inflate,h,T.fixed_tree A e h]
  · simp [inflate,h,chords]

variable [Fintype E]

theorem joint_Haar :
    MeasurePreserving (fun A : E → SU2 => ((fun i : T.TreeLinks => A i),T.chords A))
      (graphHaar E) ((graphHaar T.TreeLinks).prod (graphHaar T.Chords)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) T.chosen
  let F (u : T.TreeLinks → SU2) (z : T.Chords → SU2) (j : T.Chords) :=
    T.frame (T.extendTree u) (Γ.source j) * z j * (T.frame (T.extendTree u) (Γ.target j))⁻¹
  have mf (v : V) : Measurable (fun u => T.frame (T.extendTree u) v) :=
    (T.path v).measurable_eval.comp T.extend_meas
  have mm : Measurable (Function.uncurry F) := by
    apply measurable_pi_iff.mpr
    intro j
    exact (((mf (Γ.source j)).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)).mul
      (((mf (Γ.target j)).comp measurable_fst).inv)
  have hfix (u : T.TreeLinks → SU2) : MeasurePreserving (F u) (graphHaar T.Chords) (graphHaar T.Chords) := by
    exact measurePreserving_pi (fun _ : T.Chords => H) (fun _ : T.Chords => H)
      (fun (j : T.Chords) => edge_gauge_haar (T.frame (T.extendTree u) (Γ.source j))
        (T.frame (T.extendTree u) (Γ.target j)))
  have hs := (MeasurePreserving.id (graphHaar T.TreeLinks)).skew_product (g := F) mm
    (Filter.Eventually.of_forall fun u => (hfix u).map_eq)
  have he : MeasurePreserving e (graphHaar E) ((graphHaar T.TreeLinks).prod (graphHaar T.Chords)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : E => H) T.chosen
  have hh := hs.comp he
  have eq : (fun w : (T.TreeLinks → SU2) × (T.Chords → SU2) => (id w.1,F w.1 w.2)) ∘ e =
      (fun A : E → SU2 => ((fun i : T.TreeLinks => A i),T.chords A)) := by
    funext A
    refine Prod.ext rfl ?_
    funext i
    have fr : T.frame (T.extendTree (fun j : T.TreeLinks => A j)) = T.frame A :=
      T.frame_uses_tree (fun j hj => by simp [extendTree,hj])
    change T.frame (T.extendTree (fun j : T.TreeLinks => A j)) (Γ.source i) * A i *
      (T.frame (T.extendTree (fun j : T.TreeLinks => A j)) (Γ.target i))⁻¹ = _
    rw [fr]
    rfl
  rwa [eq] at hh

theorem chord_Haar : MeasurePreserving T.chords (graphHaar E) (graphHaar T.Chords) :=
  measurePreserving_snd.comp T.joint_Haar

/-- The exact finite graph gauge-invariant integral reduced to independent
chord holonomies. Arbitrary noncommuting chords are retained. -/
theorem reduce_integral (f : C(E → SU2,ℂ))
    (hinv : ∀ (g : V → SU2) A, f (Γ.gauge g A) = f A) :
    (∫ A, f A ∂graphHaar E) = ∫ c, f (T.inflate c) ∂graphHaar T.Chords := by
  have hi := integral_map (μ := graphHaar E) T.chord_Haar.measurable.aemeasurable
    (f := fun c => f (T.inflate c)) (f.continuous.measurable.comp T.inflate_meas).aestronglyMeasurable
  rw [T.chord_Haar.map_eq] at hi
  rw [hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a => by
    change f a = f (T.inflate (T.chords a))
    rw [T.inflate_chords]
    exact (hinv (T.frame a) a).symm

#print axioms joint_Haar
#print axioms reduce_integral
end RootedTree
end LQG.Kinematics.Graph
