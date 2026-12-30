import LQG.Kinematics.AnalyticMeshFaceEmbeddedBoundary
import LQG.Kinematics.AnalyticMeshManifoldRealCylEmbedding
/-! Pinned matrix/Haar adapter. A clean face pivot is a conditional
left/right translation, possibly after inversion; no link independence
is assumed for faces. The resulting Borel boxes include every nonpivot
link, not all boundary links of the sheet. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.FaceLaw
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open FaceElimination (Cut ShellOK Valid Surface)
open GeneralAnalyticAL (quat_injective quat_one)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul)
open SpatialPW (travel_cont travel_code)
attribute [local instance] Classical.propDecidable Classical.decEq
variable {E F:Type}
def orient (f:Bool)(q:SU2):SU2:=if f then q else q⁻¹
theorem orient_cont (f:Bool):Continuous (orient f):=by cases f <;> first | exact continuous_inv | exact continuous_id
theorem orient_law (f:Bool):MeasurePreserving (orient f) H H:=by cases f <;> first | exact measurePreserving_inv H | exact MeasurePreserving.id H
theorem orient_code (f:Bool)(q:SU2):quaternion (orient f q)=signed f (quaternion q):=by cases f <;> first | exact quaternion_inv _ | rfl
def step (c:Cut E F)(a:E→SU2)(k:E):SU2:=if k=c.pivot then travel a c.boundary else a k
theorem step_code (c:Cut E F)(a:E→SU2):quaternion∘step c a=c.enter (quaternion∘a):=by
 funext i;by_cases eq:i=c.pivot
 · subst i;simp only [Function.comp_apply,step,if_pos rfl,FaceElimination.Cut.enter,FaceElimination.here,FaceElimination.Cut.literal,travel_code]
 · simp only [Function.comp_apply,step,if_neg eq,FaceElimination.Cut.enter,FaceElimination.there _ _ eq]
abbrev Outside (p:E):={e:E//e≠p}
abbrev On (p:E):={e:E//¬e≠p}
def fill (p:E)(x:Outside p→SU2)(e:E):SU2:=if h:e≠p then x ⟨e,h⟩ else 1
theorem fill_cont (p:E):Continuous (fill p):=by
 apply continuous_pi;intro e;by_cases h:e≠p
 · simpa [fill,h] using (continuous_apply (⟨e,h⟩:Outside p):Continuous (fun x:Outside p→SU2=>x ⟨e,h⟩))
 · simpa [fill,h] using (continuous_const:Continuous (fun _:Outside p→SU2=>(1:SU2)))
theorem spectator_word {p:E}{w:SignedWord E}(miss:FaceElimination.lacks p w)(a:E→SU2):
 travel (fill p (fun i=>a i.val)) w=travel a w:=by
 apply quat_injective;rw [travel_code,travel_code];apply FaceElimination.word_congr
 intro k hk;have ne:k≠p:=fun eq=>miss (eq ▸ hk);simp [fill,ne]
def shear (c:Cut E F)(x:Outside c.pivot→SU2)(y:On c.pivot→SU2)(j:On c.pivot):SU2:=
 (travel (fill c.pivot x) c.before*orient c.forward (y j))*travel (fill c.pivot x) c.after
theorem literal (c:Cut E F)(a:E→SU2):travel a c.boundary=
 (travel a c.before*orient c.forward (a c.pivot))*travel a c.after:=by
 apply quat_injective;rw [travel_code,spin_mul,spin_mul,orient_code,travel_code,travel_code]
 exact (c.literal (quaternion∘a)).symm
variable [Fintype E]
theorem shear_law (c:Cut E F):MeasurePreserving (fun t:(Outside c.pivot→SU2)×(On c.pivot→SU2)=>(t.1,shear c t.1 t.2))
 ((graphHaar (Outside c.pivot)).prod (graphHaar (On c.pivot))) ((graphHaar (Outside c.pivot)).prod (graphHaar (On c.pivot))):=by
 apply (MeasurePreserving.id (graphHaar (Outside c.pivot))).skew_product
 · apply measurable_pi_iff.mpr;intro j
   exact ((((travel_cont c.before).comp ((fill_cont _).comp continuous_fst)).mul
     ((orient_cont c.forward).comp ((continuous_apply j).comp continuous_snd))).mul
       ((travel_cont c.after).comp ((fill_cont _).comp continuous_fst))).measurable
 · apply Filter.Eventually.of_forall;intro x
   have one (j:On c.pivot):MeasurePreserving (fun q:SU2=>(travel (fill _ x) c.before*orient c.forward q)*travel (fill _ x) c.after) H H:=
     (measurePreserving_mul_right H _).comp ((measurePreserving_mul_left H _).comp (orient_law _))
   exact (measurePreserving_pi (fun _:On c.pivot=>H) (fun _=>H) one).map_eq
theorem step_law (c:Cut E F)(ok:c.clean):MeasurePreserving (step c) (graphHaar E) (graphHaar E):=by
 let D:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:E=>SU2) (fun e=>e≠c.pivot)
 have d:MeasurePreserving D (graphHaar E) ((graphHaar (Outside c.pivot)).prod (graphHaar (On c.pivot))):=
   measurePreserving_piEquivPiSubtypeProd (fun _:E=>H) (fun e=>e≠c.pivot)
 let σ:=(fun t:(Outside c.pivot→SU2)×(On c.pivot→SU2)=>(t.1,shear c t.1 t.2))
 have proj (a:E→SU2):D (step c a)=σ (D a):=by
   apply Prod.ext
   · funext i;exact if_neg i.property
   · funext i;have eq:i.val=c.pivot:=Classical.not_not.mp i.property
     change (if i.val=c.pivot then travel a c.boundary else a i.val)=_
     rw [if_pos eq,literal]
     change _=(travel (fill c.pivot (fun i=>a i.val)) c.before*orient c.forward (a i.val))*travel (fill _ (fun i=>a i.val)) c.after
     rw [spectator_word ok.1,spectator_word ok.2,eq]
 have eq:step c=D.symm∘σ∘D:=by funext a;apply D.injective;exact (proj a).trans (D.apply_symm_apply _).symm
 rw [eq];exact (MeasurePreserving.symm D d).comp ((shear_law c).comp d)
def whole:List (Cut E F)→(E→SU2)→(E→SU2)
 | [],a=>a | c::cs,a=>whole cs (step c a)
theorem whole_law (p:List (Cut E F))(ok:ShellOK p):MeasurePreserving (whole p) (graphHaar E) (graphHaar E):=by
 induction p with
 | nil=>exact MeasurePreserving.id _
 | cons c cs ih=>exact (ih ok.2.2).comp (step_law c ok.1)
theorem whole_code (p:List (Cut E F))(a:E→SU2):quaternion∘whole p a=FaceElimination.forward p (quaternion∘a):=by
 induction p generalizing a with
 | nil=>rfl
 | cons c cs ih=>change quaternion∘whole cs (step c a)=_;rw [ih,step_code];rfl
theorem original (p:List (Cut E F))(ok:ShellOK p)(a:E→SU2)(c:Cut E F)(h:c∈p):
 whole p a c.pivot=travel a c.boundary:=by
 apply quat_injective;rw [travel_code];exact (congrFun (whole_code p a) c.pivot).trans (FaceElimination.original_face p ok (quaternion∘a) c h)
theorem untouched (p:List (Cut E F))(a:E→SU2)(e:E)(outside:∀c∈p,e≠c.pivot):whole p a e=a e:=by
 apply quat_injective;exact (congrFun (whole_code p a) e).trans (FaceElimination.spectator p (quaternion∘a) e outside)
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
theorem manifold_rectangles (J:Finset (Arc M))(p:List (Cut (SpatialPW.Links J) F))(ok:ShellOK p)
 (sets:SpatialPW.Links J→Set SU2)(m:∀i,MeasurableSet (sets i)):
 law ((whole p∘SpatialPW.hols J)⁻¹' (Set.pi Set.univ sets))=∏i,H (sets i):=by
 rw [((whole_law p ok).comp (SpatialPW.physical_product J)).measure_preimage (MeasurableSet.univ_pi m).nullMeasurableSet]
 exact Measure.pi_pi _ _
#print axioms step_law
#print axioms whole_law
#print axioms manifold_rectangles
end LQG.Kinematics.Graph.ManifoldAL.FaceLaw
