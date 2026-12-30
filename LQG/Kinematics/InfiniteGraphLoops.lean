import LQG.Kinematics.IntervalTransport
import LQG.Kinematics.SpinLoopCharacters

/-! All links on a single, possibly infinite graph, rather than only on an
interval. Independent link Haar leaves actual cycle degrees of freedom. A
simple oriented closed walk has Haar-distributed holonomy and normalized
spin-character observables, despite its gauge transformation by conjugation. -/
noncomputable section
namespace LQG.Kinematics.Graph.Infinite
open MeasureTheory MeasureTheory.Measure
variable {V E : Type*} {Γ : Graph V E}
abbrev edgeLaw (E : Type*) : Measure (E → SU2) := infinitePi (fun _ : E => H)

theorem gauge (Γ : Graph V E) (g : V → SU2) :
    MeasurePreserving (Γ.gauge g) (edgeLaw E) (edgeLaw E) := by
  let f (e : E) (u : SU2) := g (Γ.source e) * u * (g (Γ.target e))⁻¹
  have hf (e : E) : MeasurePreserving (f e) H H := edge_gauge_haar _ _
  have hm : Measurable (Γ.gauge g) := measurable_pi_iff.mpr fun e => (hf e).measurable.comp (measurable_pi_apply e)
  refine ⟨hm,?_⟩
  change (infinitePi (fun _ : E => H)).map (fun a e => f e (a e)) = _
  rw [infinitePi_map_pi (fun _ : E => H) (fun e => (hf e).measurable)]
  simp_rw [(hf _).map_eq]

def ordered : (n : ℕ) → (Fin n → SU2) → SU2
  | 0,_ => 1
  | n+1,a => a 0 * ordered n (fun i => a i.succ)

theorem ordered_Haar (n : ℕ) :
    MeasurePreserving (ordered (n+1)) (graphHaar (Fin (n+1))) H := by
  induction n with
  | zero =>
    have h : ordered 1 = (fun a : Fin 1 → SU2 => a 0) := by funext a; simp [ordered]
    rw [h]; exact measurePreserving_eval _ 0
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n+1)+1) => SU2) 0
    have he : MeasurePreserving e (graphHaar (Fin ((n+1)+1))) (H.prod (graphHaar (Fin (n+1)))) :=
      measurePreserving_piFinSuccAbove _ 0
    have h := contract_haar.comp (((MeasurePreserving.id H).prod ih).comp he)
    have eq : contract ∘ (Prod.map id (ordered (n+1)) ∘ e) = ordered ((n+1)+1) := by
      funext a; change a 0 * ordered (n+1) (fun i => a ((0 : Fin ((n+1)+1)).succAbove i)) = _
      simp [Fin.zero_succAbove,ordered]
    rwa [eq] at h

def orient (reverse : Bool) (u : SU2) := if reverse then u⁻¹ else u

theorem signed_haar (n : ℕ) (e : Fin (n+1) ↪ E) (rev : Fin (n+1) → Bool) :
    MeasurePreserving (fun a : E → SU2 => ordered (n+1) (fun i => orient (rev i) (a (e i))))
      (edgeLaw E) H := by
  have hi (i : Fin (n+1)) : MeasurePreserving (orient (rev i)) H H := by
    cases rev i
    · exact MeasurePreserving.id H
    · exact reverse_haar
  exact (ordered_Haar n).comp ((measurePreserving_pi (fun _ : Fin (n+1) => H)
    (fun _ : Fin (n+1) => H) hi).comp (Interval.distinct_frames e))

def signedEdges {x y : V} : Γ.Walk x y → List (E × Bool)
  | .nil _ => []
  | .cons (.fwd e) p => (e,false) :: signedEdges p
  | .cons (.bwd e) p => (e,true) :: signedEdges p

private theorem eval_stepList {x y : V} (w : Γ.Walk x y) (a : E → SU2) :
    w.eval a = ((signedEdges w).map (fun p => orient p.2 (a p.1))).prod := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [Walk.eval,Step.eval,signedEdges,ih,orient]

private theorem ofFn_ordered (k : ℕ) (f : Fin k → SU2) : (List.ofFn f).prod = ordered k f := by
  induction k with
  | zero => simp [ordered]
  | succ k ih => simp [List.ofFn_succ, ordered,ih]

/-- The certificate uses each underlying unoriented edge once, in the exact
order and orientation prescribed by the *typed walk*. It is not sufficient
for an arbitrary closed walk to have Haar holonomy (e.g. a retracing walk). -/
theorem walk_haar {x y : V} (w : Γ.Walk x y) (n : ℕ) (e : Fin (n+1) ↪ E)
    (rev : Fin (n+1) → Bool) (h : signedEdges w = List.ofFn (fun i => (e i,rev i))) :
    MeasurePreserving (fun a : E → SU2 => w.eval a) (edgeLaw E) H := by
  have eq : (fun a : E → SU2 => w.eval a) =
      (fun a => ordered (n+1) (fun i => orient (rev i) (a (e i)))) := by
    funext a; rw [eval_stepList,h,List.map_ofFn]; exact ofFn_ordered _ _
  rw [eq]; exact signed_haar n e rev

theorem loop_character_orthonormal {x : V} (w : Γ.Walk x x) (n : ℕ)
    (e : Fin (n+1) ↪ E) (rev : Fin (n+1) → Bool)
    (h : signedEdges w = List.ofFn (fun i => (e i,rev i))) (j k : ℕ) :
    (∫ a, Spin.character j (w.eval a) * star (Spin.character k (w.eval a)) ∂edgeLaw E) =
      if j=k then 1 else 0 := by
  have mp := walk_haar w n e rev h
  have hc (l : ℕ) : Continuous (Spin.character l) := (Spin.Dc l).matrix_trace
  have hm := integral_map (μ := edgeLaw E) mp.measurable.aemeasurable
    (f := fun u => Spin.character j u * star (Spin.character k u)) ((hc j).mul (hc k).star).aestronglyMeasurable
  rw [mp.map_eq] at hm
  exact hm.symm.trans (Spin.character_orthonormal j k)

#print axioms gauge
#print axioms walk_haar
#print axioms loop_character_orthonormal
end LQG.Kinematics.Graph.Infinite
