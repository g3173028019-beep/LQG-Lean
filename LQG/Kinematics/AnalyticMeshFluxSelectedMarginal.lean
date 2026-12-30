import LQG.Kinematics.AnalyticMeshNonabelianPrivateAverage
/-! Connect the conditional Haar replacement to geometrically admissible
smearings on the actual disk. Unacted data may include arbitrary matter
observables in addition to all other independent gravitational link values.
No prior product state, no right-translation action on the coarse link,
and no measurable choice of half rotations is presumed. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R S Ω B:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {ps:List (Input R)}{D:Chart ps}{a:Occurrence D}{t:R}{d:PrivateDisk D a t}
def PulseChart.readLink (P:PulseChart d)(W:GeometricRead P.fine.m)(o:Occurrence D):Spin R:=
 directedValue (projectFine P.includeMarks W) o.atom
def PulseChart.readRest (P:PulseChart d)(W:GeometricRead P.fine.m)(os:List (Occurrence D)):List (Spin R):=os.map (P.readLink W)
theorem list_equal_on {X Y:Type}(L:List X)(f g:X→Y)(h:∀x∈L,f x=g x):L.map f=L.map g:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>simp only [List.map_cons,h x List.mem_cons_self,ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
structure AdmittedPulses (d:PrivateDisk D a t) where
 allowed:(V R→Spin R)→Prop
 realize:∀k:Spin R,0≤k.val.s→∃K,allowed K ∧ d.supports K ∧ K (a.path.path t)=k
theorem one_link_replacement (complete:orderComplete R)(P:PulseChart d)(inside:openRange a.atom.lo a.atom.hi t)
 (pulses:AdmittedPulses d)(Y:TestHaar R S)(E:(Ω→S)→S)(data:Ω→GeometricRead P.fine.m)(matter:Ω→B)
 (os:List (Occurrence D))(quiet:∀b∈os,b∈basis D ∧ b.key≠a.key)(F:Spin R→List (Spin R)→B→S)
 (valid:∀v,Y.admissible (fun q=>F q (P.readRest (data v) os) (matter v)))
 (inv:∀K,pulses.allowed K→d.supports K→
   E (fun v=>let z:=(data v).acted d.H K;F (P.readLink z a) (P.readRest z os) (matter v))=
   E (fun v=>F (P.readLink (data v) a) (P.readRest (data v) os) (matter v)))
 (swap:Y.I (fun q=>E (fun v=>F (P.L (data v)*q*P.U (data v)) (P.readRest (data v) os) (matter v)))=
   E (fun v=>Y.I (fun q=>F (P.L (data v)*q*P.U (data v)) (P.readRest (data v) os) (matter v)))):
 E (fun v=>F (P.readLink (data v) a) (P.readRest (data v) os) (matter v))=
 E (fun v=>Y.I (fun q=>F q (P.readRest (data v) os) (matter v))):=by
 let G:=fun (x:Spin R)(b:List (Spin R)×B)=>F x b.1 b.2
 let rest:=fun v=> (P.readRest (data v) os,matter v)
 have raw (v:Ω):P.readLink (data v) a=P.L (data v)*P.U (data v):=by
   let K:=fun _:V R=>(1:Spin R)
   exact (P.exact complete K (fun _ _=>rfl) inside (data v)).1
 let base:=(fun v=>F (P.readLink (data v) a) (P.readRest (data v) os) (matter v))
 have same:base=(fun v=>G (P.L (data v)*P.U (data v)) (rest v)):=funext (fun v=>by dsimp [G,base,rest];rw [raw])
 have step (q:Spin R):E (fun v=>G (P.L (data v)*q*P.U (data v)) (rest v))=E (fun v=>G (P.L (data v)*P.U (data v)) (rest v)):=by
   obtain ⟨k,square,kpos⟩:=spin_half complete q
   obtain ⟨K,yes,sup,atP⟩:=pulses.realize k kpos
   have changed (v:Ω):
      F (P.readLink ((data v).acted d.H K) a) (P.readRest ((data v).acted d.H K) os) (matter v)
      =G (P.L (data v)*q*P.U (data v)) (rest v):=by
     have e:=P.exact complete K sup inside (data v)
     have rd:=e.2.1;change P.readLink ((data v).acted d.H K) a=_ at rd;rw [atP,square] at rd
     have others:P.readRest ((data v).acted d.H K) os=P.readRest (data v) os:=
       list_equal_on os _ _ (fun b h=>e.2.2 b (quiet b h).1 (quiet b h).2)
     dsimp only [G,rest];rw [rd,others]
   exact (congrArg E (funext changed)).symm.trans ((inv K yes sup).trans (congrArg E same))
 exact (congrArg E same).trans (private_conditional Y E (fun v=>P.L (data v)) (fun v=>P.U (data v)) rest G valid step swap)
#print axioms one_link_replacement
end LQG.Kinematics.AnalyticMesh
