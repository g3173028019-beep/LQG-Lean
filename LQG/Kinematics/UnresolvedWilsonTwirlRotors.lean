import LQG.Kinematics.WilsonComponentGraphOrbits
/-! Honest unit-quaternion lifts of the twelve orientation-preserving
signed cyclic permutations. Their exact first and second rotation
averages will allow Haar moments at an unresolved graph puncture to
be calculated pointwise before integration. A finite integration
rule here is not a replacement of the spatial SU(2) gauge group. -/
namespace LQG.Kinematics.PetalOrientation.Tetra
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
inductive Sign where | id | i | j | k deriving DecidableEq
inductive Phase where | id | forward | backward deriving DecidableEq
def signQ : Sign→Q R
  | .id=>Q.eye | .i=>⟨0,V.ex⟩ | .j=>⟨0,V.ey⟩ | .k=>⟨0,V.ez⟩
def signV : Sign→V R→V R
  | .id,v=>v | .i,v=>⟨v.x,-v.y,-v.z⟩ | .j,v=>⟨-v.x,v.y,-v.z⟩ | .k,v=>⟨-v.x,-v.y,v.z⟩
def cyclicQ (h:R):Phase→Q R
  | .id=>Q.eye | .forward=>⟨h,⟨h,h,h⟩⟩ | .backward=>⟨h,⟨-h,-h,-h⟩⟩
def cyclicV : Phase→V R→V R
  | .id,v=>v | .forward,v=>⟨v.z,v.x,v.y⟩ | .backward,v=>⟨v.y,v.z,v.x⟩
theorem sign_unit (s:Sign):(signQ (R:=R) s).norm=1:=by
  cases s <;> dsimp [signQ,Q.eye,V.zero,V.ex,V.ey,V.ez,Q.norm,V.dot] <;> grind
theorem cyclic_unit (h:R) (hh:2*h=1) (s:Phase):(cyclicQ h s).norm=1:=by
  cases s <;> dsimp [cyclicQ,Q.eye,V.zero,Q.norm,V.dot] <;> grind
theorem sign_action (s:Sign) (v:V R):(signQ s).act v=signV s v:=by
  cases s <;> apply V.ext <;> dsimp [Q.act,signQ,signV,Q.prod,Q.bar,Q.eye,V.ex,V.ey,V.ez,V.zero,V.plus,V.scale,V.cross,V.neg,V.dot] <;> grind
theorem cyclic_action (h:R) (hh:2*h=1) (s:Phase) (v:V R):(cyclicQ h s).act v=cyclicV s v:=by
  cases s <;> apply V.ext <;> dsimp [Q.act,cyclicQ,cyclicV,Q.prod,Q.bar,Q.eye,V.zero,V.plus,V.scale,V.cross,V.neg,V.dot] <;> grind

def lift (h:R) (s:Sign) (p:Phase):Q R:=(signQ s).prod (cyclicQ h p)
theorem lifts_unit (h:R) (hh:2*h=1) (s:Sign) (p:Phase):(lift h s p).norm=1:=by
  rw [lift,Q.norm_prod,sign_unit,cyclic_unit _ hh];grind
theorem lifts_action (h:R) (hh:2*h=1) (s:Sign) (p:Phase) (v:V R):
    (lift h s p).act v=signV s (cyclicV p v):=by rw [lift,Q.act_prod,sign_action,cyclic_action _ hh]
def sum4 (f:Sign→R):R:=f .id+f .i+f .j+f .k
def sum3 (f:Phase→R):R:=f .id+f .forward+f .backward
def sum12 (f:Sign→Phase→R):R:=sum3 fun p=>sum4 fun s=>f s p

theorem odd_cancel (d:R) (v w:V R):sum4 (fun s=>d-2*(signV s v).dot w)=4*d:=by
  dsimp [sum4,signV,V.dot];grind
theorem even_sign (v w:V R):sum4 (fun s=>(2*(signV s v).dot w)*(2*(signV s v).dot w))=
    16*(v.x*v.x*w.x*w.x+v.y*v.y*w.y*w.y+v.z*v.z*w.z*w.z):=by
  dsimp [sum4,signV,V.dot];grind
theorem first (d:R) (v w:V R):sum12 (fun s p=>d-2*(signV s (cyclicV p v)).dot w)=12*d:=by
  unfold sum12;rw [show (fun p=>sum4 (fun s=>d-2*(signV s (cyclicV p v)).dot w))=(fun _=>4*d) from funext (fun _=>odd_cancel ..)]
  dsimp [sum3];grind
theorem centered (v w:V R): sum12 (fun s p=>(2*(signV s (cyclicV p v)).dot w)*(2*(signV s (cyclicV p v)).dot w))
    =16*v.dot v*w.dot w:=by
  dsimp only [sum12,sum3];rw [even_sign,even_sign,even_sign]
  dsimp [cyclicV,V.dot];grind
#print axioms lifts_action
#print axioms centered
end LQG.Kinematics.PetalOrientation.Tetra
