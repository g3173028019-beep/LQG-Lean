import LQG.Kinematics.WilsonGraphFrame
/-! Gluing two actual punctured tori to a genus-two relator. Keep the
seam C = [g,h] rather than incorrectly imposing [g,h]=[k,l]=1.
The second handle has boundary p C⁻¹. One mixed Wilson trace reads the
cosine of the residual relative U(1) angle; the additional mixed trace
with C inserted reads its sine. All formulas are actual quaternion words. -/
namespace LQG.Kinematics.GenusTwoSeam
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def handle {G:Type}[Mul G][Inv G](g h:G):G:=((g*h)*g⁻¹)*h⁻¹
theorem relation {G:Type}[One G][Mul G][Inv G][Laws G](g h:G):
 (handle g h)⁻¹*g=h*g*h⁻¹:=by
 simp only [handle,inv_mul,inv_inv,Laws.assoc,Laws.inverseL,Laws.unitR]
def axis (d s:R):Q R:=⟨d,⟨0,0,s⟩⟩
theorem actual_parallel (g h:Spin R)(d s:R)(seam:(handle g h).val=axis d s):
 s*g.val.v.z=(1-d)*g.val.s:=by
 have id:=congrArg (fun q:Spin R=>q.val.tr) (relation g h)
 change ((((handle g h).val.bar).prod g.val).tr)=((h.val.prod g.val).prod h.val.bar).tr at id
 rw [seam,Q.tr_conjugate _ _ h.property] at id
 dsimp [Q.tr,axis,Q.prod,Q.bar,V.dot,V.neg] at id;grind
def radius (g:Q R):R:=g.v.x^2+g.v.y^2
theorem amplitude (g:Spin R)(d s:R)(round:d*d+s*s=1)(noncentral:s≠0)
 (par:s*g.val.v.z=(1-d)*g.val.s):
 (1+d)*radius g.val=1+d-2*g.val.s^2:=by
 have u:=g.property
 have k:=congrArg (fun e:R=>e*e) par
 have nd:d≠1:=by intro eq;grind
 dsimp [radius,Q.norm,V.dot] at *;grind
def mean (g k:Q R):R:=g.s*k.s-g.v.z*k.v.z
theorem untwisted_mean (d s:R)(g k:Q R)(round:d*d+s*s=1)(nz:s≠0)
 (x:s*g.v.z=(1-d)*g.s)(y:(-s)*k.v.z=(1-d)*k.s):
 (1+d)*mean g k=2*g.s*k.s:=by
 have w:=congrArg (fun z:R=>z*((-s)*k.v.z)) x
 have w':=congrArg (fun z:R=>(1-d)*g.s*z) y
 have nd:d≠1:=by intro eq;grind
 dsimp [mean];grind
theorem twisted_mean (d s:R)(g k:Q R)(round:d*d+s*s=1)(nz:s≠0)
 (x:s*g.v.z=(1-d)*g.s)(y:s*k.v.z=(1+d)*k.s):
 mean g k=0:=by
 have w:=congrArg (fun z:R=>z*(s*k.v.z)) x
 have w':=congrArg (fun z:R=>(1-d)*g.s*z) y
 dsimp [mean];grind
def cosRead (g k:Q R):R:=mean g k-(g.prod k).s
def sinRead (d s:R)(g k:Q R):R:=
 d*(g.prod k).s-((axis d s).prod (g.prod k)).s -s*(g.s*k.v.z+k.s*g.v.z)
theorem mixed_cos (g k:Q R):cosRead g k=g.v.x*k.v.x+g.v.y*k.v.y:=by
 dsimp [cosRead,mean,Q.prod,V.dot];grind
theorem mixed_sin (d s:R)(g k:Q R):sinRead d s g k=s*(g.v.x*k.v.y-g.v.y*k.v.x):=by
 dsimp [sinRead,axis,Q.prod,V.dot,V.cross,V.scale,V.plus];grind
theorem circle (d s:R)(g k:Q R):
 s^2*(cosRead g k)^2+(sinRead d s g k)^2=s^2*radius g*radius k:=by
 rw [mixed_cos,mixed_sin];dsimp [radius];grind
def twist (v w:R)(k:Q R):Q R:=((axis v w).prod k).prod (axis v w).bar
theorem actual_twist (v w:R)(round:v*v+w*w=1)(k:Q R):
 (twist v w k).s=k.s ∧ (twist v w k).v.z=k.v.z ∧
 (twist v w k).v.x=(v*v-w*w)*k.v.x-2*v*w*k.v.y ∧
 (twist v w k).v.y=2*v*w*k.v.x+(v*v-w*w)*k.v.y:=by
 dsimp [twist,axis,Q.prod,Q.bar,V.dot,V.cross,V.plus,V.neg,V.scale];grind
/-- Unit direction in the two-dimensional normal plane is recovered
uniquely whenever both transverse handle components are nonzero. -/
theorem invert_magnetic_readout (g k l:Q R)(d s:R)(nz:s≠0)(rad:radius g≠0)
 (x:cosRead g k=cosRead g l)(y:sinRead d s g k=sinRead d s g l):
 k.v.x=l.v.x ∧ k.v.y=l.v.y:=by
 simp only [mixed_cos,mixed_sin] at x y
 have z:g.v.x*k.v.y-g.v.y*k.v.x=g.v.x*l.v.y-g.v.y*l.v.x:=by grind
 dsimp [radius] at rad
 have a:=congrArg (fun t:R=>g.v.x*t) x;have b:=congrArg (fun t:R=>g.v.y*t) x
 have c:=congrArg (fun t:R=>g.v.x*t) z;have e:=congrArg (fun t:R=>g.v.y*t) z
 grind
#print axioms actual_parallel
#print axioms amplitude
#print axioms twisted_mean
#print axioms circle
#print axioms actual_twist
#print axioms invert_magnetic_readout
end LQG.Kinematics.GenusTwoSeam
