import LQG.Kinematics.PolymerBipyramidOrientationReference
/-! The regular bipyramid's *entire* finite action on vertices of the
nine-bond embedded scaffold. Arbitrary automorphisms must preserve the
unique missing edge NS; orientation is dealt with by the actual real
germ determinant, not by assuming the maps are rigid motions. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer
open Lean.Grind Tetra
inductive Turns | zero | one | two deriving DecidableEq
def turn:Turns→Site→Site | .zero,v=>v | .one,v=>cyc v | .two,v=>cyc (cyc v)
def zflip:Site→Site | .north=>.south | .south=>.north | v=>v
/-- The last Boolean is the *additional improper reflection* in ABC. -/
abbrev Word:=Turns×Bool×Bool
def image (w:Word)(v:Site):Site:=
 let p:=if w.2.2 then zflip v else v
 turn w.1 (if w.2.1 then inv p else p)
def permList (f:Site→Site):List Site:=[f .a,f .b,f .c,f .north,f .south]
def words:List Word:=[(.zero,false,false),(.one,false,false),(.two,false,false),
 (.zero,true,false),(.one,true,false),(.two,true,false),
 (.zero,false,true),(.one,false,true),(.two,false,true),
 (.zero,true,true),(.one,true,true),(.two,true,true)]
def absent (n s:Site):Bool:=(n=.north ∧ s=.south) ∨ (n=.south ∧ s=.north)
private theorem forallSite {P:Site→Prop}:
 (P .a ∧ P .b ∧ P .c ∧ P .north ∧ P .south) ↔ ∀j,P j:=
 ⟨fun ⟨a,b,c,n,s⟩ j=>by cases j <;> assumption,fun h=>⟨h _,h _,h _,h _,h _⟩⟩
private local instance decSite (P:Site→Prop) [DecidablePred P]:Decidable (∀j,P j):=decidable_of_iff _ forallSite
private theorem exhaust:∀a b c n s:Site, [a,b,c,n,s].Nodup→absent n s=true→
 words.any (fun w=>decide (permList (image w)=[a,b,c,n,s]))=true:=by decide
theorem full_incidence (f:Site→Site)(distinct:(permList f).Nodup)(hole:absent (f .north) (f .south)=true):
 ∃w:Word,f=image w:=by
 have h:=exhaust (f .a) (f .b) (f .c) (f .north) (f .south) distinct hole
 obtain ⟨w,_,hw⟩:=List.any_eq_true.mp h
 have he:=_root_.of_decide_eq_true hw
 simp only [permList,List.cons.injEq] at he
 refine ⟨w,?_⟩;funext j;cases j <;> simp_all
variable {R:Type} [CommRing R]
def tri (f:Site→Site):R:=
 det (minusV (vertex (f .b)) (vertex (f .a))) (minusV (vertex (f .c)) (vertex (f .a)))
     (minusV (vertex (f .north)) (vertex (f .a)))
theorem actual_sign (w:Word):tri (R:=R) (image w)=if w.2.2 then -3 else 3:=by
 obtain ⟨r,t,p⟩:=w;cases r <;> cases t <;> cases p <;>
 dsimp [tri,image,turn,cyc,inv,zflip,vertex,minusV,det,dot,cross,add,scale] <;> grind
theorem rigid_realizes (r:Turns)(b:Bool)(j:Site):
 vertex (image (r,b,false) j)=
 (match r with | .zero=>fun x:V R=>x | .one=>rotate | .two=>fun x=>rotate (rotate x))
 (if b then flip (vertex j) else vertex j):=by
 cases r <;> cases b <;> dsimp [image,turn] <;> simp only [(anchored (R:=R) _).1,(anchored (R:=R) _).2]
#print axioms full_incidence
#print axioms actual_sign
#print axioms rigid_realizes
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer
