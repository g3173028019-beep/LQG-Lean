import LQG.Continuum.ReggeNullWaveFocusing
/-! Actual two-surface lattice ray. The second square is selected at the
displaced, finite-mesh endpoint, not the smooth one. Two independently
translated meshes can use any one-sided convention on a crease.
A and B are interpolation amplitudes: physical tidal strengths 2A,4B. -/
namespace LQG.Continuum.NullBeam
open Std Lean.Grind NullImpulse NullWaveTrain
variable {R:Type}[CommRing R]
def plusRead (A h:R)(w:R→R)(x:Vec R):Vec R:=
 let p:=cell A h (w x.x) (w x.y); ⟨p.a,p.b⟩
def crossRead (B h:R)(w:R→R)(x:Vec R):Vec R:=
 diamond B h (w (x.x+x.y)) (w (x.x-x.y))
def measured (r:Ray R)(v:Vec R):Ray R:=⟨r.p,add r.v v⟩
def middle (A h L:R)(w:R→R)(r:Ray R):Ray R:=
 free L (measured r (plusRead A h w r.p))
def outRay (A B h L H:R)(w z:R→R)(r:Ray R):Ray R:=
 let m:=middle A h L w r;free H (measured m (crossRead B h z m.p))
def ideal (A B L H:R)(r:Ray R):Ray R:=
 free H (pair (2*A) 0 0 (4*B) L r)
private theorem read_as_error (r:Ray R)(a b:R)(v:Vec R):
 measured r v=offset (kick a b r) (sub v (tidal a b r.p)):=by
 simp only [measured,NullWaveTrain.offset,kick,add,sub,Vec.mk.injEq,Ray.mk.injEq];grind
theorem measured_transfer (A B h L H:R)(w z:R→R)(r:Ray R):
 let m:=middle A h L w r
 let e:=sub (plusRead A h w r.p) (tidal (2*A) 0 r.p)
 let d:=sub (crossRead B h z m.p) (tidal 0 (4*B) m.p)
 let q:=outRay A B h L H w z r;let p:=ideal A B L H r
 sub q.v p.v=add (add e (smul L (tidal 0 (4*B) e))) d ∧
 sub q.p p.p=add (smul L e) (smul H (sub q.v p.v)):=by
 let m:=middle A h L w r
 let e:=sub (plusRead A h w r.p) (tidal (2*A) 0 r.p)
 let d:=sub (crossRead B h z m.p) (tidal 0 (4*B) m.p)
 have M:m=free L (offset (kick (2*A) 0 r) e):=by
   unfold m middle e;rw [← read_as_error]
 have S:measured m (crossRead B h z m.p)=perturbed (2*A) (4*B) L r e d:=by
   rw [read_as_error m 0 (4*B)];unfold perturbed;rw [←M]
 change sub (free H (measured m (crossRead B h z m.p))).v (ideal A B L H r).v=_ ∧
   sub (free H (measured m (crossRead B h z m.p))).p (ideal A B L H r).p=
   add (smul L e) (smul H (sub (free H (measured m (crossRead B h z m.p))).v (ideal A B L H r).v))
 rw [S];exact error_transfer (2*A) (4*B) L H r e d
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def Covers (h:R)(w:R→R):Prop:=∀x,0≤x-w x ∧ x-w x≤h
def Tube (c:R)(v:Vec R):Prop:=(-c≤v.x ∧ v.x≤c) ∧ (-c≤v.y ∧ v.y≤c)
theorem plus_error (A h:R)(w:R→R)(x:Vec R)(aw:0≤A)(hw:Covers h w):
 Tube (A*h) (sub (plusRead A h w x) (tidal (2*A) 0 x)):=by
 let i:=w x.x;let j:=w x.y
 have T:=strict_grid_velocity A h i j (x.x-i) (x.y-j) aw
   (hw x.x).1 (hw x.x).2 (hw x.y).1 (hw x.y).2
 have px:i+(x.x-i)=x.x:=by grind
 have py:j+(x.y-j)=x.y:=by grind
 dsimp only at T;rw [px,py] at T
 exact ⟨⟨T.1,T.2.1⟩,T.2.2⟩
theorem cross_error (B h:R)(w:R→R)(x:Vec R)(bw:0≤B)(hw:Covers h w):
 Tube (2*B*h) (sub (crossRead B h w x) (tidal 0 (4*B) x)):=by
 let s:=x.x+x.y;let t:=x.x-x.y;let i:=w s;let j:=w t
 have T:=diamond_grid_velocity B h i j (s-i) (t-j) x.x x.y bw
   (show x.x+x.y=i+(s-i) by unfold s;grind)
   (show x.x-x.y=j+(t-j) by unfold t;grind)
   (hw s).1 (hw s).2 (hw t).1 (hw t).2
 exact ⟨⟨T.1,T.2.1⟩,T.2.2⟩
def rateV (A B L:R):R:=A+L*(4*B)*A+2*B
def rateP (A B L H:R):R:=L*A+H*rateV A B L
private theorem final_step {l u x y C D:R}(lp:0≤l)(up:0≤u)
 (X: -C≤x ∧ x≤C)(Y: -D≤y ∧ y≤D):
 -(l*C+u*D)≤l*x+u*y ∧ l*x+u*y≤l*C+u*D:=by
 have xl:=OrderedRing.mul_le_mul_of_nonneg_left X.1 lp
 have xu:=OrderedRing.mul_le_mul_of_nonneg_left X.2 lp
 have yl:=OrderedRing.mul_le_mul_of_nonneg_left Y.1 up
 have yu:=OrderedRing.mul_le_mul_of_nonneg_left Y.2 up;grind
/-- Uniform in the ray labels and both square choices. In particular
the estimate still compares the actual endpoint positions at a caustic. -/
theorem measured_error (A B h L H:R)(w z:R→R)(r:Ray R)
 (ap:0≤A)(bp:0≤B)(hp:0≤h)(lp:0≤L)(jp:0≤H)(W:Covers h w)(Z:Covers h z):
 let q:=outRay A B h L H w z r;let p:=ideal A B L H r
 Tube (rateV A B L*h) (sub q.v p.v) ∧ Tube (rateP A B L H*h) (sub q.p p.p):=by
 let m:=middle A h L w r
 let e:=sub (plusRead A h w r.p) (tidal (2*A) 0 r.p)
 let d:=sub (crossRead B h z m.p) (tidal 0 (4*B) m.p)
 let q:=outRay A B h L H w z r;let p:=ideal A B L H r
 have X:Tube (A*h) e:=plus_error A h w r.p ap W
 have Y:Tube (2*B*h) d:=cross_error B h z m.p bp Z
 have EQ:sub q.v p.v=add (add e (smul L (tidal 0 (4*B) e))) d ∧
   sub q.p p.p=add (smul L e) (smul H (sub q.v p.v)):=measured_transfer ..
 have two:0≤2*B:=by grind
 have four:0≤4*B:=by grind
 have E:=OrderedRing.mul_nonneg ap hp;have F:=OrderedRing.mul_nonneg two hp
 have Vx:=propagated_component E F lp four X.1 X.2 Y.1
 have Vy:=propagated_component E F lp four X.2 X.1 Y.2
 have V:Tube (rateV A B L*h) (sub q.v p.v):=by
   rw [EQ.1];dsimp only [Tube,add,smul,tidal,rateV];dsimp only at Vx Vy;grind
 have Px:=final_step lp jp X.1 V.1
 have Py:=final_step lp jp X.2 V.2
 refine ⟨V,?_⟩;change Tube (rateP A B L H*h) (sub q.p p.p);rw [EQ.2]
 dsimp only [Tube,rateP,add,smul];grind
end ordered
#print axioms measured_transfer
#print axioms measured_error
end LQG.Continuum.NullBeam
