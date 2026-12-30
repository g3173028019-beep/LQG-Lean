import LQG.Continuum.PachnerThreeThreeNormal
/-! Direct spin-connection check, independent of the closed Regge Hessian.
The three 4-simplices with common timelike hinge 012 can be realized
separately after changing a single boundary squared length s34. Identify
their four-vertex seams by actual oriented Lorentz isometries. The net
normal-plane holonomy is not identity. No interior edge can be tuned.
All coordinates, gluing maps and tests are rational. -/
namespace LQG.Continuum.ReggeCube.ThreeThree
structure FourQ where
 t:Rat
 x:Rat
 y:Rat
 z:Rat
 deriving Repr,DecidableEq
def qpoint (i:Nat):FourQ:=
 let p:=point i
 ⟨p.t,p.x,p.y,p.z⟩
def deltaQ (u v:FourQ):FourQ:=⟨u.t-v.t,u.x-v.x,u.y-v.y,u.z-v.z⟩
def mink (v w:FourQ):Rat:= -v.t*w.t+v.x*w.x+v.y*w.y+v.z*w.z
def lenQ (u v:FourQ):Rat:=mink (deltaQ u v) (deltaQ u v)
def turn (c s:Rat)(v:FourQ):FourQ:=⟨v.t,v.x,c*v.y-s*v.z,s*v.y+c*v.z⟩
theorem lorentz_turn {c s:Rat}(circle:c^2+s^2=1)(v w:FourQ):
 mink (turn c s v) (turn c s w)=mink v w:=by simp only [mink,turn];grind
theorem inverse_turn {c s:Rat}(circle:c^2+s^2=1)(v:FourQ):
 turn c (-s) (turn c s v)=v:=by
 cases v; simp only [turn, FourQ.mk.injEq]; grind

def ca:Rat:=99/101
def sn:Rat:=20/101
theorem circle:ca^2+sn^2=1:=by decide +kernel
/-- Chart 0 is 01234; chart 1 is 01245; chart 2 is 01253. -/
def chart (r i:Nat):FourQ:=if r=0 ∧ i=4 then turn ca sn (qpoint i) else qpoint i
def active (r i:Nat):Bool:=
 match r with
 | 0=>i != 5
 | 1=>i != 3
 | _=>i != 4

theorem length_data (r:Fin 3)(i j:Fin 6)(I:active r.val i.val=true)(J:active r.val j.val=true):
 lenQ (chart r.val i.val) (chart r.val j.val)=
 (s i.val j.val:Rat)+(if (i.val=3 ∧ j.val=4) ∨ (i.val=4 ∧ j.val=3) then 72/101 else 0):=by
 revert r i j;decide +kernel

def seam (r:Nat)(v:FourQ):FourQ:=if r=0 then turn ca (-sn) v else v
theorem glue (r:Fin 3)(i:Fin 6)(H:active r.val i.val=true)
 (J:active ((r.val+1)%3) i.val=true):
 seam r.val (chart r.val i.val)=chart ((r.val+1)%3) i.val:=by
 revert r i;decide +kernel

/-- Positive oriented openings of the three actual normal wedges.
No choice of a reflection or a reversed simplex is used. -/
def area2 (u v:FourQ):Rat:=u.y*v.z-u.z*v.y
theorem correct_sheet:
 area2 (chart 0 3) (chart 0 4)=158/101 ∧
 area2 (chart 1 4) (chart 1 5)=2 ∧ area2 (chart 2 5) (chart 2 3)=2:=by decide +kernel

/-- On the oriented normal plane the shared fourth vertex fixes each
gluing rotation uniquely; there is no arbitrary transport matrix. -/
private theorem chart04_value:chart 0 4=⟨-2,0,-119/101,79/101⟩:=by decide +kernel
private theorem chart14_value:chart 1 4=⟨-2,0,-1,1⟩:=by decide +kernel
theorem forced_seam (c q:Rat):
 (turn c q (chart 0 4)=chart 1 4→c=ca ∧ q= -sn) ∧
 (turn c q (chart 1 5)=chart 2 5→c=1 ∧ q=0) ∧
 (turn c q (chart 2 3)=chart 0 3→c=1 ∧ q=0):=by
 constructor
 · intro H
   rw [chart04_value,chart14_value] at H
   have a:=congrArg FourQ.y H;have b:=congrArg FourQ.z H
   change c*(-119/101)-q*(79/101)= -1 at a
   change q*(-119/101)+c*(79/101)=1 at b
   dsimp [ca,sn];grind
 · constructor
   · intro H
     have a:=congrArg FourQ.y H;have b:=congrArg FourQ.z H
     change c*(-1)-q*(-1)= -1 at a;change q*(-1)+c*(-1)= -1 at b
     grind
   · intro H
     have a:=congrArg FourQ.y H;have b:=congrArg FourQ.z H
     change c*2-q*0=2 at a;change q*2+c*0=0 at b
     grind

def hol (v:FourQ):FourQ:=seam 2 (seam 1 (seam 0 v))
theorem genuine_curvature:
 hol ⟨0,0,1,0⟩=⟨0,0,99/101,-20/101⟩ ∧ hol ⟨0,0,1,0⟩≠⟨0,0,1,0⟩:=by decide +kernel
theorem fixes_hinge (i:Fin 3):hol (qpoint i.val)=qpoint i.val:=by revert i;decide +kernel
#print axioms length_data
#print axioms forced_seam
#print axioms genuine_curvature
end LQG.Continuum.ReggeCube.ThreeThree
