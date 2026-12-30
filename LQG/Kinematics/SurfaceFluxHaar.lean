import LQG.Kinematics.PolygonalTransport
/-! A Haar-preserving triangular transformation of the frame variables.
The conjugating frame at a surface intersection is not statistically
independent of the entire field: it must be kept fixed. Splitting two
independent copies by a deterministic set of flags proves invariance
even for an uncountable set of simultaneous punctures. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} (active:I→Prop) [DecidablePred active]
abbrev Array (I : Type*) := I→SU2
def mix (p:Array I × Array I) (i:I) := if active i then p.2 i else p.1 i
def pick (i:I) (p:SU2×SU2) := if active i then p.2 else p.1

theorem pick_haar (i:I) : MeasurePreserving (pick active i) (H.prod H) H := by
  by_cases h:active i
  · have eq : pick active i = Prod.snd := by funext x; simp [pick,h]
    rw [eq]; exact measurePreserving_snd
  · have eq : pick active i = Prod.fst := by funext x; simp [pick,h]
    rw [eq]; exact measurePreserving_fst

theorem mix_haar : MeasurePreserving (mix active) ((edgeLaw I).prod (edgeLaw I)) (edgeLaw I) := by
  have zip : MeasurePreserving (fun p:Array I × Array I=>fun i=>(p.1 i,p.2 i))
      ((edgeLaw I).prod (edgeLaw I)) (infinitePi fun _:I=>H.prod H) :=
    ⟨measurable_pi_iff.mpr (fun i=>((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)),
     infinitePi_prod_infinitePi (fun _:I=>H)⟩
  have select : MeasurePreserving (fun q:I→SU2×SU2=>fun i=>pick active i (q i))
      (infinitePi fun _:I=>H.prod H) (edgeLaw I) := by
    refine ⟨measurable_pi_iff.mpr (fun i=>(pick_haar active i).measurable.comp (measurable_pi_apply i)),?_⟩
    rw [infinitePi_map_pi (fun _:I=>H.prod H) (fun i=>(pick_haar active i).measurable)]
    simp_rw [(pick_haar active _).map_eq]
  exact select.comp zip

variable (anchor:I→I) (h:I→SU2)
def twist (a:Array I) (i:I) :=
  if active i then (a (anchor i) * h i * (a (anchor i))⁻¹) * a i else a i
def moveCopy (b c:Array I) (i:I) := (b (anchor i)*h i*(b (anchor i))⁻¹)*c i

theorem moveCopy_haar (b:Array I) : MeasurePreserving (moveCopy anchor h b) (edgeLaw I) (edgeLaw I) := by
  have m (i:I) : MeasurePreserving (fun x:SU2=>(b (anchor i)*h i*(b (anchor i))⁻¹)*x) H H :=
    measurePreserving_mul_left H _
  refine ⟨measurable_pi_iff.mpr (fun i=>(m i).measurable.comp (measurable_pi_apply _)),?_⟩
  change (edgeLaw I).map (fun c i=>(b (anchor i)*h i*(b (anchor i))⁻¹)*c i)=_
  rw [infinitePi_map_pi (fun _:I=>H) (fun i=>(m i).measurable)]; simp_rw [(m _).map_eq]

theorem twist_haar (pinned : ∀i,active i→¬active (anchor i)) :
    MeasurePreserving (twist active anchor h) (edgeLaw I) (edgeLaw I) := by
  let lift (p : Array I × Array I) := (p.1,moveCopy anchor h p.1 p.2)
  have ml : MeasurePreserving lift ((edgeLaw I).prod (edgeLaw I)) ((edgeLaw I).prod (edgeLaw I)) := by
    apply (MeasurePreserving.id (edgeLaw I)).skew_product (g:=moveCopy anchor h)
    · apply measurable_pi_iff.mpr; intro i
      change Measurable (fun p : Array I × Array I => (p.1 (anchor i)*h i*(p.1 (anchor i))⁻¹)*p.2 i)
      fun_prop
    · exact Filter.Eventually.of_forall (fun b=>(moveCopy_haar anchor h b).map_eq)
  have eq : twist active anchor h ∘ mix active = mix active ∘ lift := by
    funext p i; by_cases a:active i
    · simp [twist,mix,lift,moveCopy,a,pinned i a]
    · simp [twist,mix,lift,a]
  have m : Measurable (twist active anchor h) := by
    apply measurable_pi_iff.mpr; intro i; by_cases a:active i
    · simp only [twist,ite_eq_left a]; fun_prop
    · simpa only [twist,ite_eq_right a] using (measurable_pi_apply i : Measurable (fun x:Array I=>x i))
  refine ⟨m,?_⟩
  conv_lhs => rw [←(mix_haar active).map_eq]
  rw [Measure.map_map m (mix_haar active).measurable,eq,← Measure.map_map (mix_haar active).measurable ml.measurable,
    ml.map_eq,(mix_haar active).map_eq]

theorem twist_mul (k:I→SU2) (pinned : ∀i,active i→¬active (anchor i)) (a:Array I) :
    twist active anchor h (twist active anchor k a)=twist active anchor (fun i=>h i*k i) a := by
  funext i; by_cases yes:active i
  · simp [twist,yes,pinned i yes,mul_assoc]
  · simp [twist,yes]

#print axioms twist_haar
#print axioms twist_mul
end LQG.Kinematics.Graph.PL.Surface
