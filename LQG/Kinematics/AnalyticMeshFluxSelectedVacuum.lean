import LQG.Kinematics.AnalyticMeshFluxSelectedMarginal
/-! Iterate the *actual* puncture replacement on a finite list of independent
coarse gravitational links. Surviving spectators have their original law.
The admissibility ledger below concerns only bounded/legitimate observable
tests actually used in the finite induction and their partial averages. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R S Ω B:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {ps:List (Input R)}{D:Chart ps}
def averageHead (Y:TestHaar R S)(F:List (Spin R)→B→S)(rest:List (Spin R))(b:B):S:=Y.I (fun x=>F (x::rest) b)
def productAverage (Y:TestHaar R S):Nat→(List (Spin R)→B→S)→B→S
 | 0,F,b=>F [] b
 | n+1,F,b=>productAverage Y n (averageHead Y F) b
structure Experiment (target:Occurrence D)(obs:Ω→Occurrence D→Spin R) where
 t:R
 inner:openRange target.atom.lo target.atom.hi t
 disk:PrivateDisk D target t
 P:PulseChart disk
 allowed:AdmittedPulses disk
 sample:Ω→GeometricRead P.fine.m
 coherent:∀v,∀o∈basis D,P.readLink (sample v) o=obs v o
def rawList (obs:Ω→Occurrence D→Spin R)(os:List (Occurrence D))(v:Ω):List (Spin R):=os.map (obs v)
theorem Experiment.matches {o:Occurrence D}{obs:Ω→Occurrence D→Spin R}(X:Experiment o obs)(v:Ω)(es:List (Occurrence D))
 (inB:∀b∈es,b∈basis D):X.P.readRest (X.sample v) es=rawList obs es v:=
 list_equal_on _ _ _ (fun b m=>X.coherent v b (inB b m))
structure AdmissibleStep (a:Occurrence D)(es:List (Occurrence D))(obs:Ω→Occurrence D→Spin R)(X:Experiment a obs)
 (Y:TestHaar R S)(E:(Ω→S)→S)(matter:Ω→B)(F:List (Spin R)→B→S):Prop where
 sectionTest:∀v,Y.admissible (fun q=>F (q::X.P.readRest (X.sample v) es) (matter v))
 invariant:∀K,X.allowed.allowed K→X.disk.supports K→
   E (fun v=>let z:=(X.sample v).acted X.disk.H K;F (X.P.readLink z a::X.P.readRest z es) (matter v))=
   E (fun v=>F (X.P.readLink (X.sample v) a::X.P.readRest (X.sample v) es) (matter v))
 fubini:Y.I (fun q=>E (fun v=>F ((X.P.L (X.sample v)*q*X.P.U (X.sample v))::X.P.readRest (X.sample v) es) (matter v)))=
   E (fun v=>Y.I (fun q=>F ((X.P.L (X.sample v)*q*X.P.U (X.sample v))::X.P.readRest (X.sample v) es) (matter v)))
def hasPulseTests (Y:TestHaar R S)(E:(Ω→S)→S)(obs:Ω→Occurrence D→Spin R)(matter:Ω→B):
 (es:List (Occurrence D))→(List (Spin R)→B→S)→Prop
 | [],_=>True
 | a::es,F=>(∃X:Experiment a obs,AdmissibleStep a es obs X Y E matter F) ∧ hasPulseTests Y E obs matter es (averageHead Y F)
theorem selected_product (complete:orderComplete R)(Y:TestHaar R S)(E:(Ω→S)→S)(obs:Ω→Occurrence D→Spin R)
 (matter:Ω→B)(es:List (Occurrence D))(inB:∀b∈es,b∈basis D)(disjoint:(es.map Occurrence.key).Nodup)
 (F:List (Spin R)→B→S)(legit:hasPulseTests Y E obs matter es F):
 E (fun v=>F (rawList obs es v) (matter v))=E (fun v=>productAverage Y es.length F (matter v)):=by
 induction es generalizing F with
 | nil=>rfl
 | cons a es ih=>
   obtain ⟨⟨X,g⟩,rest⟩:=legit
   obtain ⟨fresh,distinct⟩:=List.nodup_cons.mp disjoint
   have tail:∀b∈es,b∈basis D:=fun b h=>inB b (List.mem_cons_of_mem _ h)
   have quiet (b:Occurrence D)(h:b∈es):b∈basis D ∧ b.key≠a.key:=⟨tail b h,fun eq=>fresh (List.mem_map.mpr ⟨b,h,eq⟩)⟩
   have H:=one_link_replacement complete X.P X.inner X.allowed Y E X.sample matter es quiet (fun x xs b=>F (x::xs) b) g.sectionTest g.invariant g.fubini
   have A:=inB a List.mem_cons_self
   have lhs:(fun v=>F (rawList obs (a::es) v) (matter v))=(fun v=>F (X.P.readLink (X.sample v) a::X.P.readRest (X.sample v) es) (matter v)):=by
     funext v;rw [X.coherent v a A,X.matches v es tail];rfl
   have rhs:(fun v=>Y.I (fun q=>F (q::X.P.readRest (X.sample v) es) (matter v)))=(fun v=>averageHead Y F (rawList obs es v) (matter v)):=by
     funext v;rw [X.matches v es tail];rfl
   exact (congrArg E lhs).trans (H.trans ((congrArg E rhs).trans (ih tail distinct (averageHead Y F) rest)))
#print axioms selected_product
end LQG.Kinematics.AnalyticMesh
