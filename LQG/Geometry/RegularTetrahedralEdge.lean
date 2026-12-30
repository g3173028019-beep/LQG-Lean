import LQG.Geometry.VolumeEdgeLimit
import LQG.Geometry.EqualSpinCoherentRank
/-! Independent classical sharp bound: closed equal-length Cartesian
area vectors have squared triple ≤16L³/27 for common squared length L.
Equality requires the regular tetrahedral Gram matrix, and explicit
rational vectors realize both orientations. The quantum sharp-edge
coefficient derived from magnetic recoupling is exactly this classical
maximum with j=n/2: (16/27)/2⁶=1/108. -/
namespace LQG.Geometry.RegularTetrahedralEdge
open Lean.Grind LQG.Geometry.VolumeClassicalEnvelope
set_option maxHeartbeats 2000000
structure V3 where
 x:Rat
 y:Rat
 z:Rat
def dot (a b:V3) := a.x*b.x+a.y*b.y+a.z*b.z
def add (a b:V3) : V3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def neg (a:V3) : V3 := ⟨-a.x,-a.y,-a.z⟩
def tri (a b c:V3) :=
 a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)
def fourth (a b c:V3) := neg (add (add a b) c)
def equalLength (a b c:V3) (L:Rat) :=
 dot a a=L ∧ dot b b=L ∧ dot c c=L ∧ dot (fourth a b c) (fourth a b c)=L

theorem relations (a b c:V3) (L:Rat) (h:equalLength a b c L) :
 dot a b+dot a c+dot b c= -L ∧
 (tri a b c)^2=2*(L+dot a b)*(L+dot a c)*(L+dot b c) := by
 obtain ⟨aa,bb,cc,dd⟩:=h
 have cl:dot a b+dot a c+dot b c= -L:=by unfold fourth add neg dot at *;grind
 have gram:(tri a b c)^2=dot a a*dot b b*dot c c+2*dot a b*dot a c*dot b c-
   dot a a*(dot b c)^2-dot b b*(dot a c)^2-dot c c*(dot a b)^2 := by unfold tri dot;grind
 rw [aa,bb,cc] at gram
 refine ⟨cl,?_⟩
 rw [gram]
 have repl:dot b c= -L-dot a b-dot a c:=by grind
 rw [repl];grind

theorem positivePair (a b:V3) (L:Rat) (ha:dot a a=L) (hb:dot b b=L) : 0≤L+dot a b := by
 have x:=nn_sq (a.x+b.x);have y:=nn_sq (a.y+b.y);have z:=nn_sq (a.z+b.z)
 unfold dot at *;grind

theorem amgm (a b c:Rat) (ap:0≤a) (bp:0≤b) (cp:0≤c) (sp:0<a+b+c) :
 27*a*b*c≤(a+b+c)^3 ∧ ((a+b+c)^3=27*a*b*c ↔ a=b ∧ b=c) := by
 have p:0<a+b+7*c:=by grind
 have q:0<b+c+7*a:=by grind
 have r:0<c+a+7*b:=by grind
 have u:=OrderedRing.mul_nonneg (nn_sq (a-b)) (show 0≤a+b+7*c by grind)
 have v:=OrderedRing.mul_nonneg (nn_sq (b-c)) (show 0≤b+c+7*a by grind)
 have w:=OrderedRing.mul_nonneg (nn_sq (c-a)) (show 0≤c+a+7*b by grind)
 have ex:2*((a+b+c)^3-27*a*b*c)=(a-b)^2*(a+b+7*c)+(b-c)^2*(b+c+7*a)+(c-a)^2*(c+a+7*b) := by grind
 constructor
 · grind
 · constructor
   · intro e;rw [e] at ex
     have h1:(a-b)^2*(a+b+7*c)=0:=by grind
     have h2:(b-c)^2*(b+c+7*a)=0:=by grind
     have h3:a=b := by
       apply Classical.byContradiction;intro ne
       have nz:a-b≠0:=by grind
       have z:=OrderedRing.mul_pos (LQG.Geometry.EqualSpinCoherentRank.pos_square _ nz) p;grind
     have h4:b=c := by
       apply Classical.byContradiction;intro ne
       have nz:b-c≠0:=by grind
       have z:=OrderedRing.mul_pos (LQG.Geometry.EqualSpinCoherentRank.pos_square _ nz) q;grind
     exact ⟨h3,h4⟩
   · rintro ⟨h,h'⟩;rw [h,h'];grind

theorem classical (a b c:V3) (L:Rat) (h:equalLength a b c L) (lp:0<L) :
 27*(tri a b c)^2≤16*L^3 ∧
 (27*(tri a b c)^2=16*L^3 ↔ 3*dot a b= -L ∧ 3*dot a c= -L ∧ 3*dot b c= -L) := by
 have hh:=relations _ _ _ _ h
 obtain ⟨aa,bb,cc,_⟩:=h
 let p:=L+dot a b;let q:=L+dot a c;let r:=L+dot b c
 have sp:p+q+r=2*L:=by dsimp [p,q,r];grind
 have ag:=amgm p q r (positivePair _ _ _ aa bb) (positivePair _ _ _ aa cc) (positivePair _ _ _ bb cc) (by grind)
 have t:(tri a b c)^2=2*p*q*r:=hh.2
 rw [sp] at ag
 constructor
 · grind
 · constructor
   · intro eq
     have ex:(2*L)^3=27*p*q*r:=by grind
     have e:=ag.2.mp ex;dsimp [p,q,r] at e;grind
   · rintro ⟨x,y,z⟩
     have e:p=q ∧ q=r:=by dsimp [p,q,r];grind
     have ex:=ag.2.mpr e;grind

def a : V3 := ⟨1,1,1⟩
def b : V3 := ⟨1,-1,-1⟩
def c : V3 := ⟨-1,1,-1⟩
theorem attainment : equalLength a b c 3 ∧ equalLength a c b 3 ∧ tri a b c=4 ∧ tri a c b= -4 := by
 simp only [equalLength,dot,fourth,neg,add,tri,a,b,c];grind
#print axioms classical
#print axioms attainment
end LQG.Geometry.RegularTetrahedralEdge
