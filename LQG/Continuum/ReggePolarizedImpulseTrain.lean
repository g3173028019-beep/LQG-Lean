import LQG.Continuum.ReggeNullImpulseHinges
/-! Two genuine impulses with a free Minkowski slab between them.
The transverse ray velocity is the derivative of the affine Penrose
matching. A plus impulse and a cross impulse need not commute once
the first kick has propagated to the second surface. The commutator
is a measured screen-order effect, NOT optical twist; the Jacobi
Wronskian remains exactly unchanged. -/
namespace LQG.Continuum.NullWaveTrain
open Lean.Grind Std NullImpulse
structure Vec (R:Type) where
 x:R
 y:R
structure Ray (R:Type) where
 p:Vec R
 v:Vec R
variable {R:Type}[CommRing R]
def add (x y:Vec R):Vec R:=⟨x.x+y.x,x.y+y.y⟩
def sub (x y:Vec R):Vec R:=⟨x.x-y.x,x.y-y.y⟩
def smul (t:R)(x:Vec R):Vec R:=⟨t*x.x,t*x.y⟩
def dot (x y:Vec R):R:=x.x*y.x+x.y*y.y
def tidal (a b:R)(x:Vec R):Vec R:=⟨a*x.x+b*x.y,b*x.x-a*x.y⟩
def free (L:R)(r:Ray R):Ray R:=⟨add r.p (smul L r.v),r.v⟩
def kick (a b:R)(r:Ray R):Ray R:=⟨r.p,add r.v (tidal a b r.p)⟩
def omega (r q:Ray R):R:=dot r.p q.v-dot r.v q.p
theorem impulse_symplectic (a b:R)(r q:Ray R):omega (kick a b r) (kick a b q)=omega r q:=by
 unfold omega kick add dot tidal;grind
theorem travel_symplectic (L:R)(r q:Ray R):omega (free L r) (free L q)=omega r q:=by
 unfold omega free add dot smul;grind
def pair (a b c d L:R)(r:Ray R):Ray R:=kick c d (free L (kick a b r))
theorem actual_wronskian (a b c d L:R)(r q:Ray R):
 omega (pair a b c d L r) (pair a b c d L q)=omega r q:=by
 simp only [pair,impulse_symplectic,travel_symplectic]
/-- The orientation in a mixed plus/cross pair can be observed with
the same initially parallel probes, even when the determinant alone
does not tell the pulse order. -/
theorem order_signal (a b L:R)(x:Vec R):
 sub (pair a 0 0 b L ⟨x,⟨0,0⟩⟩).v (pair 0 b a 0 L ⟨x,⟨0,0⟩⟩).v=
 ⟨-2*L*a*b*x.y,2*L*a*b*x.x⟩:=by
 simp only [pair,kick,free,add,sub,smul,tidal,Vec.mk.injEq];grind
def spread (a b L H:R)(x:Vec R):Vec R:=(free H (pair a 0 0 b L ⟨x,⟨0,0⟩⟩)).p
def area (x y:Vec R):R:=x.x*y.y-x.y*y.x
def beamArea (a b L H:R):R:=area (spread a b L H ⟨1,0⟩) (spread a b L H ⟨0,1⟩)
theorem caustic_polynomial (a b L H:R):
 beamArea a b L H=1-a^2*(L+H)^2-b^2*H^2*(1-a^2*L^2):=by
 unfold beamArea area spread pair free kick smul add tidal;grind
theorem swapped_area (a b L H:R):
 beamArea a b L H-beamArea b a L H=(b^2-a^2)*L*(L+2*H):=by
 rw [caustic_polynomial,caustic_polynomial];grind
/-- An unresolved actual lattice kick has an additive velocity error
e at the first surface and d at the second. The second is evaluated at
the displaced ray endpoint, NOT at the ideal unperturbed position. -/
def offset (r:Ray R)(e:Vec R):Ray R:=⟨r.p,add r.v e⟩
def perturbed (a b L:R)(r:Ray R)(e d:Vec R):Ray R:=
 offset (kick 0 b (free L (offset (kick a 0 r) e))) d
theorem error_transfer (a b L H:R)(r:Ray R)(e d:Vec R):
 let q:=perturbed a b L r e d
 let p:=pair a 0 0 b L r
 sub q.v p.v=add (add e (smul L (tidal 0 b e))) d ∧
 sub (free H q).p (free H p).p=add (smul L e) (smul H (sub q.v p.v)):=by
 simp only [perturbed,offset,pair,kick,free,add,sub,smul,tidal,Vec.mk.injEq];grind
/-- The diamond (π/4-rotated) transverse lattice uses s=x+y, t=x-y.
If the PL interpolant there is z(s²−t²), its physical cross profile
is 4z xy. The chain rule converts its two actual cell slopes to this
lab-frame velocity kick without an arbitrary polarization sign. -/
def diamond (z h i j:R):Vec R:=
 let p:=cell z h i j
 ⟨p.a+p.b,p.a-p.b⟩
theorem diamond_physical (z h i j x y:R):
 let p:=cell z h i j;let d:=diamond z h i j
 shift p (x+y) (x-y)=d.x*x+d.y*y+p.c ∧
 z*((x+y)^2-(x-y)^2)=4*z*x*y:=by
 simp only [shift,diamond,cell];grind
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Actual coordinate velocity kick errors for an arbitrarily
placed ray inside either grid. Left/right resolution at a crease
is immaterial for this *bound*, not an identification of the rays. -/
theorem strict_grid_velocity (A h i j s t:R)(ap:0≤A)(hs:0≤s)(hs':s≤h)(ht:0≤t)(ht':t≤h):
 let p:=cell A h i j;let v:=tidal (2*A) 0 ⟨i+s,j+t⟩;
 -(A*h)≤p.a-v.x ∧ p.a-v.x≤A*h ∧ -(A*h)≤p.b-v.y ∧ p.b-v.y≤A*h:=by
 have s0:=OrderedRing.mul_nonneg ap hs;have s1:=OrderedRing.mul_nonneg ap (show 0≤h-s by grind)
 have t0:=OrderedRing.mul_nonneg ap ht;have t1:=OrderedRing.mul_nonneg ap (show 0≤h-t by grind)
 dsimp only [cell,tidal];grind
theorem diamond_grid_velocity (z h i j s t x y:R)(ap:0≤z)
 (S:x+y=i+s)(T:x-y=j+t)(hs:0≤s)(hs':s≤h)(ht:0≤t)(ht':t≤h):
 let d:=diamond z h i j;let v:=tidal 0 (4*z) ⟨x,y⟩;
 -(2*z*h)≤d.x-v.x ∧ d.x-v.x≤2*z*h ∧ -(2*z*h)≤d.y-v.y ∧ d.y-v.y≤2*z*h:=by
 have P:=strict_grid_velocity z h i j s t ap hs hs' ht ht'
 dsimp only [diamond,cell,tidal] at P ⊢
 have eqs:=congrArg (fun r=>2*z*r) S;have eqt:=congrArg (fun r=>2*z*r) T
 grind
end ordered
#print axioms actual_wronskian
#print axioms caustic_polynomial
#print axioms error_transfer
#print axioms diamond_grid_velocity
end LQG.Continuum.NullWaveTrain
