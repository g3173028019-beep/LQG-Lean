import LQG.Kinematics.CurvedCommonCuts
/-! For arbitrary overlapping/reversed analytic segment queries, not only
a graph with disjoint edges, the observed holonomies are obtained by
explicit words in adjacent common-mesh cells. The reconstruction applies
to a competing law satisfying the actual geometric composition relation
almost surely for each specified triple; no uncountable intersection of
measure-one events is used. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory PL Finset
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def owner (C:Finset Request) (q:C):tracks C:=⟨q.val.1,mem_image.mpr ⟨q.val,q.property,rfl⟩⟩
def initial (J:Finset Segment) (C:Finset Request) (q:C):Fin (num J C (owner C q)+1):=
  (ordering J C (owner C q)).symm ⟨q.val.2.1,(both q.property).1⟩
def finalIdx (J:Finset Segment) (C:Finset Request) (q:C):Fin (num J C (owner C q)+1):=
  (ordering J C (owner C q)).symm ⟨q.val.2.2,(both q.property).2⟩
theorem first_time (J:Finset Segment) (C:Finset Request) (q:C):
    (mesh J C).t (owner C q) (initial J C q)=q.val.2.1:=
  congrArg Subtype.val ((ordering J C (owner C q)).apply_symm_apply _)
theorem last_time (J:Finset Segment) (C:Finset Request) (q:C):
    (mesh J C).t (owner C q) (finalIdx J C q)=q.val.2.2:=
  congrArg Subtype.val ((ordering J C (owner C q)).apply_symm_apply _)
def extract (C:Finset Request) (a:Edge→SU2) (q:C):SU2:=a (.inr q.val)
def rebuild (J:Finset Segment) (C:Finset Request) (v:(mesh J C).Atom→SU2) (q:C):SU2:=
  PL.word _ (initial J C q) (finalIdx J C q) (fun i=>v ⟨owner C q,i⟩)
theorem rebuild_meas (J:Finset Segment) (C:Finset Request):Measurable (rebuild J C):=
  measurable_pi_iff.mpr (fun q=>((PL.prefix_meas _ (initial J C q)).inv.mul (PL.prefix_meas _ (finalIdx J C q))).comp
    (measurable_pi_iff.mpr (fun i=>measurable_pi_apply (⟨owner C q,i⟩:(mesh J C).Atom))))
def ArcLaw (ν:Measure (Edge→SU2)):Prop:=
  ∀(c:AnalyticCurve) (s t u:ℝ),∀ᵐ a ∂ν,a (arc c s t)*a (arc c t u)=a (arc c s u)
theorem true_arcs:ArcLaw Curved.law:=by
  intro c s t u
  have ev (e:Edge):Measurable (fun a:Edge→SU2=>a e):=measurable_pi_apply e
  have m:MeasurableSet {a:Edge→SU2|a (arc c s t)*a (arc c t u)=a (arc c s u)}:=
    measurableSet_eq_fun ((ev (arc c s t)).mul (ev (arc c t u))) (ev (arc c s u))
  exact (ae_map_iff measurable_connection.aemeasurable m).mpr (Filter.Eventually.of_forall (fun v=>arc_join v c s t u))
theorem ratio_rule {ν:Measure (Edge→SU2)} (H:ArcLaw ν) (J:Finset Segment) (C:Finset Request):
    ∀ᵐ a ∂ν,∀k:tracks C,∀i j:Fin (num J C k+1),
    let f:=fun t=>a (arc k.val ((mesh J C).t k 0) ((mesh J C).t k t))
    a (arc k.val ((mesh J C).t k i) ((mesh J C).t k j))=(f i)⁻¹*f j:=by
  apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro i;apply ae_all_iff.mpr;intro j
  filter_upwards [H k.val ((mesh J C).t k 0) ((mesh J C).t k i) ((mesh J C).t k j)] with a h
  dsimp only;rw [←h,inv_mul_cancel_left]
theorem reconstruct_ae {ν:Measure (Edge→SU2)} (H:ArcLaw ν) (J:Finset Segment) (C:Finset Request):
    extract C =ᵐ[ν] rebuild J C ∘ (mesh J C).read:=by
  filter_upwards [ratio_rule H J C] with a h
  funext q;let k:=owner C q
  let f (t:Fin (num J C k+1)):=a (arc k.val ((mesh J C).t k 0) ((mesh J C).t k t))
  have adj:(fun i:Fin (num J C k)=>(mesh J C).read a ⟨k,i⟩)=Interval.adjacent _ f:=by
    funext i;exact h k i.castSucc i.succ
  change a (arc q.val.1 q.val.2.1 q.val.2.2)=PL.word _ (initial J C q) (finalIdx J C q) _
  rw [adj,PL.word_on_frames]
  have eq:=h k (initial J C q) (finalIdx J C q)
  change a (arc q.val.1 ((mesh J C).t (owner C q) (initial J C q)) ((mesh J C).t (owner C q) (finalIdx J C q)))=_ at eq
  rwa [first_time,last_time] at eq

def observe (C:Finset Request) (a:Edge→SU2):=(straightPart a,extract C a)
def jointBuild (J:Finset Segment) (C:Finset Request) (z:(Segment→SU2)×((mesh J C).Atom→SU2)):=(z.1,rebuild J C z.2)
theorem observed_law {ν:Measure (Edge→SU2)} (H:ArcLaw ν) (J:Finset Segment) (C:Finset Request)
    (haar:MeasurePreserving (fun a:Edge→SU2=>(straightPart a,(mesh J C).read a)) ν (PL.law.prod (Infinite.edgeLaw (mesh J C).Atom))):
    ν.map (observe C)=(PL.law.prod (Infinite.edgeLaw (mesh J C).Atom)).map (jointBuild J C):=by
  have e:observe C =ᵐ[ν] jointBuild J C ∘ (fun a:Edge→SU2=>(straightPart a,(mesh J C).read a)):=by
    filter_upwards [reconstruct_ae H J C] with a h;exact Prod.ext rfl h
  have hm:Measurable (jointBuild J C):=measurable_fst.prodMk ((rebuild_meas J C).comp measurable_snd)
  rw [Measure.map_congr e,←Measure.map_map hm haar.measurable,haar.map_eq]
#print axioms reconstruct_ae
#print axioms observed_law
end LQG.Kinematics.Graph.Curved
