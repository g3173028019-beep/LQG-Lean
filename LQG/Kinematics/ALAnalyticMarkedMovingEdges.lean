import LQG.Kinematics.WilsonFrameRank
/-! Exact global polynomial spatial shears on ordinary Cartesian
three-space, fixing an arbitrary finite bank of marked sites.
A genuine embedded arc with injective planar projection then
sweeps private disjoint subarcs. There is no compact-support claim
for analytic diffeomorphisms. -/
set_option linter.unusedSectionVars false
namespace LQG.Kinematics.PetalOrientation.MarkedShear
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def factor (x p:V R):R:=(x.x-p.x)^2+(x.y-p.y)^2
def mask (x:V R):List (V R)→R | []=>1 | p::ps=>factor x p*mask x ps
def move (ps:List (V R))(t:R)(x:V R):V R:=⟨x.x,x.y,x.z+t*mask x ps⟩
theorem freeze (ps:List (V R))(t:R)(x:V R):∀qs:List (V R),mask (move ps t x) qs=mask x qs:=by
 intro qs;induction qs with | nil=>rfl | cons q qs h=> simp only [mask,h];rfl
theorem action (ps:List (V R))(s t:R)(x:V R):move ps s (move ps t x)=move ps (s+t) x:=by
 apply V.ext
 · rfl
 · rfl
 · change x.z+t*mask x ps+s*mask (move ps t x) ps=x.z+(s+t)*mask x ps
   rw [freeze];grind
theorem identity (ps:List (V R))(x:V R):move ps 0 x=x:=by apply V.ext <;>dsimp [move]<;>grind
theorem inverse (ps:List (V R))(s:R)(x:V R):move ps (-s) (move ps s x)=x:=by
 rw [action,show -s+s=0 by grind,identity]
theorem vanishes {x:V R}(ps:List (V R))(h:x∈ps):mask x ps=0:=by
 induction ps with
 | nil=>simp at h
 | cons q qs ih=>
   rcases List.mem_cons.mp h with e|e
   · subst q;dsimp [mask,factor];grind
   · rw [mask,ih e];grind
theorem fixes (ps:List (V R)){p:V R}(h:p∈ps)(t:R):move ps t p=p:=by
 apply V.ext
 · rfl
 · rfl
 · change p.z+t*mask p ps=p.z;rw [vanishes ps h];grind
private theorem sqnn (r:R):0≤r*r:=by
 by_cases a:0≤r;exact OrderedRing.mul_nonneg a a
 have n:0≤-r:=by grind
 have b:=OrderedRing.mul_nonneg n n;grind
theorem nonzero_factor {x p:V R}(h:x.x≠p.x ∨ x.y≠p.y):factor x p≠0:=by
 have sx:0≤(x.x-p.x)*(x.x-p.x):=sqnn _
 have sy:0≤(x.y-p.y)*(x.y-p.y):=sqnn _
 intro e
 have dx:(x.x-p.x)*(x.x-p.x)=0:=by dsimp [factor] at e;grind
 have dy:(x.y-p.y)*(x.y-p.y)=0:=by dsimp [factor] at e;grind
 rcases h with h|h
 · have k:=Field.mul_inv_cancel (show x.x-p.x≠0 by grind);grind
 · have k:=Field.mul_inv_cancel (show x.y-p.y≠0 by grind);grind
theorem nonzero {x:V R}(ps:List (V R))(h:∀p∈ps,x.x≠p.x ∨ x.y≠p.y):mask x ps≠0:=by
 induction ps with
 | nil=>dsimp [mask];grind
 | cons p ps ih=>
   have f:=nonzero_factor (h p (by simp))
   have g:=ih (fun q hq=>h q (by simp [hq]))
   have fi:=Field.mul_inv_cancel f;have gi:=Field.mul_inv_cancel g
   dsimp only [mask];grind
theorem disjoint_piece {I:Type}(e:I→V R)(ps:List (V R))
 (injective:∀i j,(e i).x=(e j).x→(e i).y=(e j).y→i=j)
 (away:∀i p,p∈ps→(e i).x≠p.x ∨ (e i).y≠p.y){s t:R}(i j:I)
 (eq:move ps s (e i)=move ps t (e j)):s=t ∧ i=j:=by
 have ex:=congrArg V.x eq;have ey:=congrArg V.y eq
 dsimp only [move] at ex ey
 have h:=injective i j ex ey
 subst j;have z:=congrArg V.z eq
 have inv:=Field.mul_inv_cancel (nonzero ps (away i))
 dsimp only [move] at z;exact ⟨by grind,rfl⟩
#print axioms fixes
#print axioms inverse
#print axioms disjoint_piece
end LQG.Kinematics.PetalOrientation.MarkedShear
