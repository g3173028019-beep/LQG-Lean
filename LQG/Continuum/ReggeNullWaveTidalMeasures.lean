import LQG.Continuum.ReggeNullImpulseHinges
/-! In the impulsive null Regge lattice the true two transverse hinge
logarithms are proportional to ±h before refinement. They cannot
cancel as measures supported on individual lines at finite h. Paired
dual-cell measurements see how weak Ricci tends to zero while a Weyl
polarization stays finite. The 3×3 cubature is exact for every
polynomial of bidegree ≤(2,2); the separate analytic leaf connects
these six/36-normalized sums to the actual line and area integrals. -/
namespace LQG.Continuum.NullImpulse
open Lean.Grind Std
variable {R:Type}[CommRing R]
def dv (x y:Pt R):Pt R:=⟨x.u-y.u,x.w-y.w,x.x-y.x,x.y-y.y⟩
def twice (z:Pt R):Pt R:=⟨2*z.u,2*z.w,2*z.x,2*z.y⟩
def linear (a b:R)(v:Pt R):Pt R:=travel ⟨a,b,0⟩ v
def delta (a b:R)(v:Pt R):Pt R:=dv (linear a b v) v
def generator (a b:R)(v:Pt R):Pt R:=⟨0,2*(a*v.x+b*v.y),a*v.u,b*v.u⟩
def origin:Pt R:=⟨0,0,0,0⟩
/-- For parabolic Lorentz holonomy U, U-I is nilpotent of index ≤3.
2 log U = 2(U-I)−(U-I)^2, EXACTLY even for a large angle. -/
theorem finite_log (a b:R)(v:Pt R):
 delta a b (delta a b (delta a b v))=origin ∧
 dv (twice (delta a b v)) (delta a b (delta a b v))=twice (generator a b v):=by
 simp only [delta,dv,linear,travel,shift,origin,twice,generator,Pt.mk.injEq];grind
/-- v.u=1 is a physical transverse kick, not a Riemann scalar
defined without reference to the matching. -/
theorem sheet_tidal (A h:R):
 let normal:Pt R:=⟨1,0,0,0⟩
 let X:=vertical A h 0;let Y:=horizontal A h 0
 (generator X.a X.b normal).x=2*A*h ∧ (generator Y.a Y.b normal).y= -2*A*h ∧
 (generator X.a X.b normal).y=0 ∧ (generator Y.a Y.b normal).x=0:=by
 simp only [vertical,horizontal,generator];grind
structure BiQuad (R:Type) where
 constant:R
 x:R
 y:R
 xx:R
 xy:R
 yy:R
 xxy:R
 xyy:R
 xxyy:R
def evalTest (f:BiQuad R)(s t:R):R:=
 f.constant+f.x*s+f.y*t+f.xx*s^2+f.xy*s*t+f.yy*t^2+
 f.xxy*s^2*t+f.xyy*s*t^2+f.xxyy*s^2*t^2
def average6 (e:R)(f:R→R):R:=f (-e)+4*f 0+f e
def lineX (e:R)(f:BiQuad R):R:=average6 e (fun t=>evalTest f 0 t)
def lineY (e:R)(f:BiQuad R):R:=average6 e (fun s=>evalTest f s 0)
def area36 (e:R)(f:BiQuad R):R:=average6 e (fun s=>average6 e (fun t=>evalTest f s t))
theorem actual_probe (e:R)(f:BiQuad R):
 6*lineX e f-area36 e f= -12*f.xx*e^2-4*f.xxyy*e^4 ∧
 6*lineY e f-area36 e f= -12*f.yy*e^2-4*f.xxyy*e^4 ∧
 lineX e f-lineY e f=2*(f.yy-f.xx)*e^2:=by
 simp only [lineX,lineY,area36,average6,evalTest];grind
def ricci6 (A e:R)(f:BiQuad R):R:=2*A*(lineX e f-lineY e f)
def plus6 (A e:R)(f:BiQuad R):R:=2*A*(lineX e f+lineY e f)
theorem ricci_and_weyl (A e:R)(f:BiQuad R):
 ricci6 A e f=4*A*(f.yy-f.xx)*e^2 ∧
 6*plus6 A e f-4*A*area36 e f=
 -24*A*(f.xx+f.yy)*e^2-16*A*f.xxyy*e^4:=by
 obtain ⟨X,Y,T⟩:=actual_probe e f
 unfold ricci6 plus6;grind
/-- Sum the ACTUAL cells first. There is no use of independent
geometric noise or a cancellation assumption for distinct cells. -/
def scan (f:BiQuad R→R):List (BiQuad R)→R | []=>0 | x::xs=>f x+scan f xs
theorem measured_window (A e:R)(cs:List (BiQuad R)):
 scan (ricci6 A e) cs=4*A*e^2*scan (fun f=>f.yy-f.xx) cs ∧
 6*scan (plus6 A e) cs-4*A*scan (area36 e) cs=
 -24*A*e^2*scan (fun f=>f.xx+f.yy) cs-16*A*e^4*scan BiQuad.xxyy cs:=by
 induction cs with
 | nil=>simp only [scan];grind
 | cons f l ih=>
   obtain ⟨h1,h2⟩:=ih
   obtain ⟨v1,v2⟩:=ricci_and_weyl A e f
   simp only [scan]
   constructor
   · rw [h1,v1];grind
   · calc _=(6*plus6 A e f-4*A*area36 e f)+(6*scan (plus6 A e) l-4*A*scan (area36 e) l):=by grind only
          _=_:=by rw [h2,v2];grind only
/-- A continuous piecewise-linear test is +1 on each vertical defect
and -1 at the midpoints between its neighbours, constant along y.
The exact midpoint piecewise-linear trapezoid average in x is zero.
Retains finite microscopic Ricci when the probe chases the mesh. -/
theorem resolving_detector (A:R):
 let onEdge:R:=1;let mid:R:=-1;let xLine:=4*onEdge
 let yLine:=mid+2*onEdge+mid
 2*A*(xLine-yLine)=8*A:=by dsimp only;grind
#print axioms finite_log
#print axioms measured_window
#print axioms resolving_detector
end LQG.Continuum.NullImpulse
