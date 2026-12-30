import LQG.Kinematics.MatterLoopFiberStrata
import LQG.Kinematics.MatterHaarOrbitNull
import LQG.Kinematics.FigureEightWilsonModulus

/-! For *every* noncentral compact SU(2) matrix, uniformly construct
countably many disjoint Haar translates of its centralizer. The
base includes Q inside the fixed points of complex conjugation. The
axis is chosen from two explicit SU(2) generators after looking at
the actual matrix, not assumed to be a generic alignment. -/
namespace LQG.Kinematics.Matter.Rotors
open TwoPetal ClosedCarrier ClosedCarrier.Laws OrbitMeasure
open ClosedCarrier.RationalSpin.FigureEight (cosine sine norm_pair c_den s_den)
universe u v
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K)
structure RationalLine (s:Scalars K) where
  put:Rat→K
  zero:put 0=0
  one:put 1=1
  add:∀x y,put (x+y)=put x+put y
  mul:∀x y,put (x*y)=put x*put y
  neg:∀x,put (-x)= -put x
  inj:∀x y,put x=put y→x=y
  real:∀x,s.bar (put x)=put x
variable (L:RationalLine s)
theorem diff (x y:Rat):L.put (x-y)=L.put x-L.put y:=by
  rw [show x-y=x+(-y) from by grind,L.add,L.neg];grind
private theorem circle (t:Rat):L.put (cosine t)*L.put (cosine t)+L.put (sine t)*L.put (sine t)=1:=by
  rw [←L.mul,←L.mul,←L.add,norm_pair,L.one]
def axis (diag:Bool):U s:=if diag then phaseFrame s else flipFrame s
theorem witness_axis (a:U s) (nc:¬Central a.val):∃b:Bool,axis s b*a≠a*axis s b:=by
  by_cases m:phaseFrame s*a=a*phaseFrame s
  · refine ⟨false,?_⟩;intro n;apply nc
    have f (g:U s) (h:g*a=a*g):act s g g (Loop.encode a.val)=Loop.encode a.val:=by
      rw [←Loop.tensor,(Loop.move_char s g _).mpr (congrArg Subtype.val h)]
    have eq:=scalar_from_two_rotations s _ (f _ m) (f _ n)
    have d:=congrArg Loop.decode eq;rw [Loop.recover] at d;rw [d];apply (central_parts _).mpr
    dsimp [Loop.decode,eps,M.scale,M.prod,M.adj];grind
  · exact ⟨true,m⟩
def rotation (b:Bool) (t:Rat):U s:=⟨pencil (axis s b).val (L.put (cosine t)) (L.put (sine t)),by
  have c:=circle s L t;have i:=s.isq
  cases b <;> constructor
  · dsimp [axis,flipFrame,eps,pencil,scalar,M.scale,M.eye,M.add,M.det];grind
  · apply M.ext <;> dsimp [axis,flipFrame,eps,pencil,scalar,M.scale,M.eye,M.add,dagger,M.adj] <;>
      simp only [s.add,s.mul,s.neg,s.one,s.zero,L.real] <;> grind
  · dsimp [axis,phaseFrame,pencil,scalar,M.scale,M.eye,M.add,M.det];grind
  · apply M.ext <;> dsimp [axis,phaseFrame,pencil,scalar,M.scale,M.eye,M.add,dagger,M.adj] <;>
      simp only [s.add,s.mul,s.neg,s.one,s.zero,s.bar_i,L.real] <;> grind⟩
def relativeCos (u v:Rat):Rat:=cosine u*cosine v+sine u*sine v
def relativeSin (u v:Rat):Rat:=cosine u*sine v-sine u*cosine v
theorem ratio (b:Bool) (u v:Rat):
    ((rotation s L b u)⁻¹*rotation s L b v).val=pencil (axis s b).val (L.put (relativeCos u v)) (L.put (relativeSin u v)):=by
  change (pencil _ _ _).adj.prod (pencil _ _ _)=_
  have i:=s.isq;unfold relativeCos relativeSin;rw [L.add,diff];simp only [L.mul]
  cases b <;> apply M.ext <;> dsimp [axis,flipFrame,phaseFrame,eps,pencil,scalar,M.scale,M.eye,M.add,M.adj,M.prod] <;> grind
theorem relative_separation {u v:Rat} (hu:0≤u) (hv:0≤v) (ne:u≠v):relativeSin u v≠0:=by
  have w:relativeSin u v*(1+u*u)*(1+v*v)=2*(v-u)*(1+u*v):=by
    unfold relativeSin
    have c:=c_den u;have d:=c_den v;have f:=s_den u;have g:=s_den v
    calc (cosine u*sine v-sine u*cosine v)*(1+u*u)*(1+v*v)=
           (cosine u*(1+u*u))*(sine v*(1+v*v))-(sine u*(1+u*u))*(cosine v*(1+v*v)):=by grind
         _=_:=by rw [c,d,f,g];grind
  intro eq;rw [eq] at w
  have pos:=Rat.mul_nonneg hu hv
  have key:(v-u)*(1+u*v)=0:=by grind
  rcases Rat.mul_eq_zero.mp key with left|right <;> grind
theorem changed {b:Bool} {a:U s} (nc:axis s b*a≠a*axis s b) {u v:Rat} (hu:0≤u) (hv:0≤v) (ne:u≠v):
    orbit a (rotation s L b u)≠orbit a (rotation s L b v):=by
  intro e
  let i:=rotation s L b u;let j:=rotation s L b v
  have f:orbit a (i⁻¹*j)=a:=(left_stabilizer a i j).mpr e.symm
  have comm:=(stays a (i⁻¹*j)).mp f
  have m:=congrArg Subtype.val comm
  change ((i⁻¹*j).val).prod a.val=a.val.prod ((i⁻¹*j).val) at m
  rw [show (i⁻¹*j).val=_ from ratio s L b u v] at m
  have nz:L.put (relativeSin u v)≠0:=by
    intro z;exact relative_separation hu hv ne (L.inj _ _ (z.trans L.zero.symm))
  have inv:=Lean.Grind.Field.mul_inv_cancel nz
  have a1:=congrArg M.a m;have a2:=congrArg M.b m;have a3:=congrArg M.c m;have a4:=congrArg M.d m
  dsimp [pencil,scalar,M.scale,M.eye,M.add,M.prod] at a1 a2 a3 a4
  apply nc;apply Subtype.ext;change (axis s b).val.prod a.val=a.val.prod (axis s b).val
  apply M.ext <;> dsimp [M.prod] <;> grind
include L
theorem infinite_orbit (a:U s) (nc:¬Central a.val):∃r:Nat→U s,∀j k,orbit a (r j)=orbit a (r k)→j=k:=by
  obtain ⟨b,h⟩:=witness_axis s a nc
  refine ⟨fun n=>rotation s L b (n:Rat),?_⟩
  intro j k e;by_cases p:j=k
  · exact p
  · exfalso;apply changed s L h (u:=(j:Rat)) (v:=(k:Rat)) Rat.natCast_nonneg Rat.natCast_nonneg (fun h=>p (Rat.natCast_inj.mp h));exact e
variable {R:Type v} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem compact_centralizer_null (μ:FiniteBorel (U s) R) (arch:ArchBound R) (a:U s)
    (meas:μ.meas (stabilizer a)) (nc:¬Central a.val):μ.mass (stabilizer a)=0:=by
  obtain ⟨r,inj⟩:=infinite_orbit s L a nc;exact stabilizer_null μ arch a meas r inj
#print axioms changed
#print axioms infinite_orbit
#print axioms compact_centralizer_null
end LQG.Kinematics.Matter.Rotors
