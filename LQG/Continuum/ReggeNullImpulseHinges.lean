import Std
/-! Exact Lorentzian cut-and-paste geometry of a sampled impulsive
plus-polarized plane wave. The doubled conjugate null coordinate
w=2v makes the identities integral-polynomial. Minkowski interval is
dx²+dy²-du dw. Shift v on u=0 by a continuous, piecewise affine H.
The two affine extensions across each crease differ by a nontrivial
null rotation fixing precisely its null hinge (up to a zero jump).
This is a classical selected geometry, not an EPRL saddle calculation.
Primary comparison: van de Meent 1106.5380 §§III-IV, and Penrose
junctions as in 1905.00225. -/
namespace LQG.Continuum.NullImpulse
open Std Lean.Grind
structure Pt (R:Type) where
 u:R
 w:R
 x:R
 y:R
structure Patch (R:Type) where
 a:R
 b:R
 c:R
variable {R:Type}[CommRing R]
def shift (p:Patch R)(x y:R):R:=p.a*x+p.b*y+p.c
def travel (p:Patch R)(z:Pt R):Pt R:=
 ⟨z.u,z.w+2*shift p z.x z.y+(p.a^2+p.b^2)*z.u,z.x+p.a*z.u,z.y+p.b*z.u⟩
def sum (p q:Patch R):Patch R:=⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def neg (p:Patch R):Patch R:=⟨-p.a,-p.b,-p.c⟩
def quad (z t:Pt R):R:=(z.x-t.x)^2+(z.y-t.y)^2-(z.u-t.u)*(z.w-t.w)
theorem isometry (p:Patch R)(z t:Pt R):quad (travel p z) (travel p t)=quad z t:=by
 unfold quad travel shift;grind
theorem compose (p q:Patch R)(z:Pt R):travel q (travel p z)=travel (sum p q) z:=by
 simp only [travel,shift,sum,Pt.mk.injEq];grind
theorem inverse (p:Patch R)(z:Pt R):travel (neg p) (travel p z)=z:=by
 rw [compose];cases z;simp only [sum,neg,travel,shift,Pt.mk.injEq];grind
theorem cut_is_the_actual_profile (p:Patch R)(w x y:R):
 travel p ⟨0,w,x,y⟩=⟨0,w+2*shift p x y,x,y⟩:=by
 simp only [travel,Pt.mk.injEq];grind

/-- On [i,i+h]×[j,j+h], interpolate A(x²-y²) from its four real
vertices. Both ways of triangulating the square give the same plane. -/
def cell (A h i j:R):Patch R:=⟨A*(2*i+h),-A*(2*j+h),A*(j*(j+h)-i*(i+h))⟩
theorem interpolation_error (A h i j s t:R):
 shift (cell A h i j) (i+s) (j+t)-A*((i+s)^2-(j+t)^2)
 =A*(s*(h-s)-t*(h-t)):=by unfold shift cell;grind
def vertical (A h edge:R):Patch R:=⟨2*A*h,0,-2*A*h*edge⟩
def horizontal (A h edge:R):Patch R:=⟨0,-2*A*h,2*A*h*edge⟩
theorem crease_x (A h i j:R):sum (neg (cell A h i j)) (cell A h (i+h) j)=
 vertical A h (i+h):=by simp only [sum,neg,cell,vertical,Patch.mk.injEq];grind
theorem crease_y (A h i j:R):sum (neg (cell A h i j)) (cell A h i (j+h))=
 horizontal A h (j+h):=by simp only [sum,neg,cell,horizontal,Patch.mk.injEq];grind
theorem hinge_x (A h edge w y:R):travel (vertical A h edge) ⟨0,w,edge,y⟩=⟨0,w,edge,y⟩:=by
 simp only [travel,shift,vertical,Pt.mk.injEq];grind
theorem hinge_y (A h edge w x:R):travel (horizontal A h edge) ⟨0,w,x,edge⟩=⟨0,w,x,edge⟩:=by
 simp only [travel,shift,horizontal,Pt.mk.injEq];grind
theorem vertex_closure (A h i j:R)(z:Pt R):
 travel (neg (horizontal A h j)) (travel (neg (vertical A h i))
 (travel (horizontal A h j) (travel (vertical A h i) z)))=z:=by
 repeat rw [compose]
 cases z
 simp only [sum,neg,travel,shift,Pt.mk.injEq];grind
/-- Differential of ray matching: an incoming tangent orthogonal
transverse to the impulse receives the cell's actual slope. Constant
v translations do not contribute. On any displacement of cell
origins, differences sample the EXACT finite-volume tidal tensor,
with no continuum geodesic data assumed. -/
def velocity (p:Patch R)(u dx dy:R):R×R:=(dx+p.a*u,dy+p.b*u)
theorem actual_tidal (A h i j dx dy u vx vy:R):
 let q:=velocity (cell A h (i+dx) (j+dy)) u vx vy
 let p:=velocity (cell A h i j) u vx vy
 (q.1-p.1,q.2-p.2)=(2*A*u*dx,-2*A*u*dy):=by
 simp only [velocity,cell,Prod.mk.injEq];grind
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem interpolation_uniform (A h i j s t:R)(ap:0≤A)(sp:0≤s)(sb:s≤h)(tp:0≤t)(tb:t≤h):
 let e:=shift (cell A h i j) (i+s) (j+t)-A*((i+s)^2-(j+t)^2);
 -(A*h^2)≤4*e ∧ 4*e≤A*h^2:=by
 have S:=OrderedRing.mul_nonneg sp (show 0≤h-s by grind)
 have T:=OrderedRing.mul_nonneg tp (show 0≤h-t by grind)
 have ss:0≤(h-2*s)^2:=OrderedRing.sq_nonneg
 have tt:0≤(h-2*t)^2:=OrderedRing.sq_nonneg
 have U:-(h^2)≤4*(s*(h-s)-t*(h-t)):=by grind
 have V:4*(s*(h-s)-t*(h-t))≤h^2:=by grind
 have u:=OrderedRing.mul_le_mul_of_nonneg_left U ap
 have v:=OrderedRing.mul_le_mul_of_nonneg_left V ap
 dsimp only;rw [interpolation_error];constructor <;> grind
end ordered
#print axioms isometry
#print axioms crease_x
#print axioms actual_tidal
#print axioms interpolation_uniform
end LQG.Continuum.NullImpulse
