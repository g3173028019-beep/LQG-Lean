import LQG.Kinematics.AnalyticMeshRealRelativeFaceBank
/-! Physical product law: the retained faces from denominator n are
independent even of *every* frozen denominator-m elementary sublink.
The old denominator-m faces can therefore be observed simultaneously.
Actual shared-link subdivision is proved before disintegration. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open CommonGrid (Edge pieces word cell)
open CommonGrid.Observer (good)
open SpatialPW (travel_code travel_cont)
open GeneralAnalyticAL (quat_injective)
open WilsonMatrix.HiddenLink (quaternion)
attribute [local instance] Classical.propDecidable Classical.decEq
def step (k l:ℕ):ℝ:=pitch k*pitch l
theorem hpos (k l:ℕ):0<step k l:=mul_pos (pitch_pos k) (pitch_pos l)
theorem units (k l:ℕ):((l:ℝ)+1)*step k l=pitch k ∧ ((k:ℝ)+1)*step k l=pitch l:=by
 constructor <;> dsimp [step,pitch] <;> field_simp <;> ring
def small (k l:ℕ)(A:Arc Three→SU2):Good (k+1) (l+1)→SU2:=fun f=>unit_mesh k A f.val
def remembered (k l:ℕ)(A:Arc Three→SU2):old (k+1) (l+1)→SU2:=fun e=>A (Common.unitEdge (hpos k l) e.val)
def readAll (k l:ℕ)(A:Arc Three→SU2):wholeBank (k+1) (l+1) (Nat.zero_lt_succ _)→SU2:=
 fun u=>A (Common.unitEdge (hpos k l) u.val)
theorem readAll_law (k l:ℕ):MeasurePreserving (readAll k l) law (graphHaar _) :=
 FaceLaw.arcs_product _ (fun h=>Common.apart _ (fun e=>h (Subtype.ext e)))
theorem doubled (k l:ℕ):MeasurePreserving (fun A=>(small k l A,remembered k l A)) law
 ((graphHaar (Good (k+1) (l+1))).prod (graphHaar (old (k+1) (l+1)))):=by
 let hm:=Nat.zero_lt_succ l
 have mp:MeasurePreserving (output hm∘readAll k l) law _ :=(bank_law hm).comp (readAll_law k l)
 have each (f:Good (k+1) (l+1)):∀ᵐ A ∂law,unit_mesh k A f.val=
   travel (fun e=>A (Common.unitEdge (hpos k l) e)) (word (cell (l+1) hm f.val)):=by
   have v:=Common.coarse_face (hpos k l) l f.val
   rw [(units k l).1] at v;exact v
 have same:(output hm∘readAll k l)=ᵐ[law](fun A=>(small k l A,remembered k l A)):=by
   filter_upwards [ae_all_iff.mpr each] with A faces
   apply Prod.ext
   · funext f;rw [show small k l A f=unit_mesh k A f.val from rfl,faces f]
     apply quat_injective;rw [travel_code,travel_code];apply word_congr;intro e member
     change quaternion (A (Common.unitEdge (hpos k l) (tag (k+1) (l+1) hm e).val))=_
     rw [onTag (inFace hm f.val e member)]
   · funext b;change A (Common.unitEdge _ (tag _ _ hm b.val).val)=A _;rw [onTag (inOld hm b.property)]
 refine ⟨(measurable_pi_iff.mpr (fun f=>(measurable_pi_apply f.val).comp (unit_joint k).measurable)).prodMk
   (measurable_pi_iff.mpr (fun b=>measurable_pi_apply _)),?_⟩
 exact (Measure.map_congr same).symm.trans mp.map_eq
def interpret {n m:ℕ}(b:old n m→SU2)(e:Grid.Edges m):SU2:=
 travel (Noise.bank b) (pieces n e)
theorem interpret_cont {n m:ℕ}:Continuous (interpret (n:=n)(m:=m)):=continuous_pi (fun e=>(travel_cont _).comp (Noise.bank_cont _))
def oldMesh {n m:ℕ}(b:old n m→SU2):Grid.Faces m→SU2:=fun f=>travel (interpret b) (steps (Grid.face f))
theorem oldMesh_cont {n m:ℕ}:Continuous (oldMesh (n:=n)(m:=m)):=continuous_pi (fun f=>(travel_cont _).comp interpret_cont)
theorem old_faces (k l:ℕ):∀ᵐ A ∂law,oldMesh (remembered k l A)=unit_mesh l A:=by
 have edge (e:Grid.Edges (l+1)):∀ᵐ A ∂law,interpret (remembered k l A) e=A (arc (pitch_pos l) e):=by
   have x:=Common.coarse_edge (hpos k l) k e;rw [(units k l).2] at x
   filter_upwards [x] with A eq;rw [eq];apply quat_injective
   unfold interpret;rw [travel_code,travel_code];apply word_congr;intro v hv
   have mem:v∈old (k+1) (l+1):=old_iff.mpr ⟨e,hv⟩;simp [Noise.bank,mem,remembered]
 filter_upwards [ae_all_iff.mpr edge] with A all;have functions:=funext all
 funext f;change travel (interpret (remembered k l A)) (steps (Grid.face f))=travel _ _;rw [functions]
#print axioms doubled
#print axioms old_faces
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
