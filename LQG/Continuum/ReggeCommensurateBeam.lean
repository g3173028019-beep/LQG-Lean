import LQG.Continuum.ReggeThreeRayDetector
/-! Commensurate apertures measure the exact optical transfer at
finite lattice pitch. This is a cancellation between two actual rays
which need not hit lattice vertices. It does not require rooting the
reference ray at a symmetric lattice point. -/
namespace LQG.Continuum.NullBeam
open Lean.Grind Std NullImpulse NullWaveTrain
variable {R:Type}[CommRing R]
def Shift (w:R→R)(d:R):Prop:=∀x,w (x+d)=w x+d
theorem shift_zero (w:R→R):Shift w 0:=by
 intro x;have z(t:R):t+0=t:=by grind
 rw [z,z]
theorem shift_neg {w:R→R}{d:R}(D:Shift w d):Shift w (-d):=by
 intro x;have e:=D (x+ -d)
 have q:x+ -d+d=x:=by grind
 rw [q] at e;grind
theorem shift_plus {w:R→R}{d t:R}(D:Shift w d)(T:Shift w t):Shift w (d+t):=by
 intro x;have q:x+(d+t)=x+d+t:=by grind
 rw [q,T,D];grind
def length (h:R):Nat→R|0=>0|n+1=>length h n+h
theorem pitch_multiple {w:R→R}{h:R}(W:Shift w h)(n:Nat):Shift w (length h n):=by
 induction n with
 | zero=>exact shift_zero w
 | succ n ih=>exact shift_plus ih W
def raysum (r q:Ray R):Ray R:=⟨add r.p q.p,add r.v q.v⟩
private theorem free_sum (D:R)(r q:Ray R):free D (raysum r q)=raysum (free D r) (free D q):=by
 simp only [free,raysum,smul,add,Ray.mk.injEq,Vec.mk.injEq];grind
private theorem measured_sum (a b:R)(r q:Ray R)(v:Vec R):
 measured (raysum r q) (add v (tidal a b q.p))=raysum (measured r v) (kick a b q):=by
 simp only [measured,raysum,kick,add,Ray.mk.injEq,Vec.mk.injEq];grind
theorem plus_translation (A h:R)(w:R→R)(o d:Vec R)(X:Shift w d.x)(Y:Shift w d.y):
 plusRead A h w (add o d)=add (plusRead A h w o) (tidal (2*A) 0 d):=by
 dsimp only [plusRead,add,cell,tidal];rw [X,Y];simp only [Vec.mk.injEq];grind
theorem cross_translation (B h:R)(w:R→R)(o d:Vec R)(X:Shift w (d.x+d.y))(Y:Shift w (d.x-d.y)):
 crossRead B h w (add o d)=add (crossRead B h w o) (tidal 0 (4*B) d):=by
 have e:o.x+d.x+(o.y+d.y)=o.x+o.y+(d.x+d.y):=by grind
 have f:o.x+d.x-(o.y+d.y)=o.x-o.y+(d.x-d.y):=by grind
 dsimp only [crossRead,diamond,cell,add,tidal];rw [e,f,X,Y];simp only [Vec.mk.injEq];grind
/-- The aligned displacement at the *second* screen is computed by
transport from the first, and is tested in the diamond coordinates.
There is no assumption that the actual rays equal their ideal values. -/
theorem commensurate_pair (A B h L H:R)(w z:R→R)(r q:Ray R)
 (X:Shift w q.p.x)(Y:Shift w q.p.y)
 (S:Shift z ((free L (kick (2*A) 0 q)).p.x+(free L (kick (2*A) 0 q)).p.y))
 (T:Shift z ((free L (kick (2*A) 0 q)).p.x-(free L (kick (2*A) 0 q)).p.y)):
 outRay A B h L H w z (raysum r q)=raysum (outRay A B h L H w z r) (ideal A B L H q):=by
 have M:middle A h L w (raysum r q)=raysum (middle A h L w r) (free L (kick (2*A) 0 q)):=by
   unfold middle
   change free L (measured (raysum r q) (plusRead A h w (add r.p q.p)))=_
   rw [plus_translation A h w r.p q.p X Y,measured_sum,free_sum]
 unfold outRay;rw [M]
 change free H (measured (raysum (middle A h L w r) (free L (kick (2*A) 0 q)))
   (crossRead B h z (add (middle A h L w r).p (free L (kick (2*A) 0 q)).p)))=_
 rw [cross_translation _ _ _ _ _ S T,measured_sum,free_sum];rfl
/-- The aperture is one unit in each direction. The three shifts have
the physical interpretation of the aperture and the principal axes
1±2AL on reaching the second impulse. The screen time H is unrestricted. -/
theorem commensurate_aperture (A B h L H:R)(w z:R→R)
 (unit:Shift w 1)(major:Shift z (1+2*A*L))(minor:Shift z (1-2*A*L)):
 gridArea A B h L H w z=beamArea (2*A) (4*B) L H:=by
 let o:Ray R:=parallel 0 0;let x:Ray R:=parallel 1 0;let y:Ray R:=parallel 0 1
 have horiz:raysum o x=x:=by simp only [o,x,parallel,raysum,add,Ray.mk.injEq,Vec.mk.injEq];grind
 have vert:raysum o y=y:=by simp only [o,y,parallel,raysum,add,Ray.mk.injEq,Vec.mk.injEq];grind
 have sx:(free L (kick (2*A) 0 x)).p.x+(free L (kick (2*A) 0 x)).p.y=1+2*A*L:=by
   dsimp only [x,parallel,free,kick,tidal,smul,add];grind
 have tx:(free L (kick (2*A) 0 x)).p.x-(free L (kick (2*A) 0 x)).p.y=1+2*A*L:=by
   dsimp only [x,parallel,free,kick,tidal,smul,add];grind
 have sy:(free L (kick (2*A) 0 y)).p.x+(free L (kick (2*A) 0 y)).p.y=1-2*A*L:=by
   dsimp only [y,parallel,free,kick,tidal,smul,add];grind
 have ty:(free L (kick (2*A) 0 y)).p.x-(free L (kick (2*A) 0 y)).p.y= -(1-2*A*L):=by
   dsimp only [y,parallel,free,kick,tidal,smul,add];grind
 have X:=commensurate_pair A B h L H w z o x unit (shift_zero w)
    (sx ▸ major) (tx ▸ major)
 have Y:=commensurate_pair A B h L H w z o y (shift_zero w) unit
    (sy ▸ minor) (ty ▸ shift_neg minor)
 rw [horiz] at X;rw [vert] at Y
 change rayArea (outRay A B h L H w z o).p (outRay A B h L H w z x).p (outRay A B h L H w z y).p=_
 rw [X,Y]
 dsimp only [x,y,parallel,rayArea,raysum,sub,add,area,beamArea,ideal,spread]
 grind
#print axioms commensurate_pair
#print axioms commensurate_aperture
end LQG.Continuum.NullBeam
