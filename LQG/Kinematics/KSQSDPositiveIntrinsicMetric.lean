import LQG.Kinematics.KSQSDIntrinsicShapeSymbol
import Std.Tactic

/-! Physical (uncompressed) shape current in the single-star positive
branch, for either genuine relative sign. Four area slopes and the two
independent opposite-pair Gram modes determine all Gauss-allowed
intrinsic metric velocities of the regular tetrahedron. -/
namespace LQG.Kinematics.KS.QSDPositiveIntrinsicMetric
open LQG.Kinematics.KS.QSDIntrinsicShapeSymbol
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open Lean.Grind
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

def zn : Array Int := #[-15,-32,47,0,-11,32,0,47,41,0,-88,-87,46,0,87,-87,-19,-32,0,45,-19,32,45,0]
def ds : Int := 200
def pden : Int := 576
def sumsq (w : Nat) := sum 4 fun k => (val zn (4*w+k))^2
theorem genuine_trace_convergence :
   4*(ds^4-ds^2*sum 6 sumsq+sum 3 (fun i=>sumsq i*sumsq (5-i)))=4973584 := by decide +kernel

def tvec (s : Int) (g : Bool) :=
  let l:=if g then gShape else e
  let t:=if g then hShape else tt
  (fun a=>9*val l a, fun a b=>s*mat t a b)
def mv (s : Int) (g : Bool) : Rat × Rat := Id.run do
  let (l,t):=tvec s g
  let rex:=(List.range 24).map (fun a=>((List.range 6).map (fun w=>
      sum 4 (fun k=>t a (4*w+k)*val zn (4*w+k)))).toArray)
  let rx:=rex.toArray
  let rs:=fun a=>sum 6 fun w=>mat rx a w
  let m:=sum 24 fun a=>val zn a*(ds*l a+rs a)
  let di:=sum 24 fun a=>
    ds^2*((l a)^2+sum 24 (fun b=>(t a b)^2))+2*ds*l a*rs a+
       sum 6 (fun w=>mat rx a w*mat rx a (5-w))
  let side:=fun a b=>ds^2*t a b+val zn b*(ds*l a+mat rx a (a/4))
  let off:=sum 24 fun a=>sum 4 fun k=>
    let b:=4*(5-a/4)+k
    side a b*side b a
  let valm:Rat:=(m:Rat)/(pden*ds^2: Int)
  let var:Rat:=((ds^2*di+off-m^2:Int):Rat)/((pden*ds^2)^2:Int)
  return (2*valm,var)

theorem true_end_signs :
  mv (-1) false = (1616153/480000,42826767191/51840000000) ∧
  mv 1 false = (1556647/480000,45372098951/51840000000) ∧
  mv (-1) true = (6088733/1440000,186098892173207/8294400000000) ∧
  mv 1 true = (7130467/1440000,234761213011607/8294400000000) := by decide +kernel

def ng (w : Nat) := sum 4 fun k => (val gShape (4*w+k))^2
theorem actual_norms :
    sum 6 ng=20*64^2 ∧ (List.range 3).all (fun i=>
      ng i*ng (5-i)≤(6*64^2)^2)=true ∧
    2*sum 24 (fun i=>sum 24 (fun j=>(mat hShape i j)^2))=935*64^2 := by decide +kernel

def bound (em ev cm cv qr ur cr sr : Rat) : Bool :=
  let gap:=em-1/1000
  ev < qr*(ev+gap^2) && qr>0 && qr<1/4 && qr*(1-qr)^3 ≤ ur^2 &&
  cm≥cr && cv≤sr^2 && cr>0 && sr>0 && ur>0 &&
  (1-qr)^2*cr -2*ur*sr-21*qr*(1-qr)>1/10

theorem positive_full_filtered :
    bound (1616153/480000) (42826767191/51840000000)
      (6088733/1440000) (186098892173207/8294400000000)
      (17/250) (23463/100000) (21141/5000) (5921/1250)=true ∧
    bound (1556647/480000) (45372098951/51840000000)
      (7130467/1440000) (234761213011607/8294400000000)
      (769/10000) (4919/20000) (49517/10000) (26601/5000)=true := by decide +kernel

section
variable {R : Type} [CommRing R]
/-- Fixed four diagonal rates and opposite-pair sums determine all
off-diagonal Gram entries. The six surplus equations are not independent
after enforcing Gauss on the true total germs. -/
theorem four_faces_two_shapes (a b c d p q r s t u : R)
    (h0 : a+p+q+r=0) (h1 : b+p+s+t=0)
    (h2 : c+q+s+u=0) (h3 : d+r+t+u=0) :
    2*(p-u) = -a-b+c+d ∧ 2*(q-t) = -a+b-c+d ∧
    2*(r-s) = -a+b+c-d ∧ 2*(p+u+q+t+r+s)= -a-b-c-d := by grind

/-- An orientation-preserving tetrahedral cyclic permutation rotates
the three opposite matchings. A nonconstant traceless mode has two
independent components over the reals. -/
theorem opposite_matching_orbit (x y : R) :
    x*(-x-y)-y*y = -(x^2+x*y+y^2) ∧
    4*(x^2+x*y+y^2)=(2*x+y)^2+3*y^2 := by grind
end
end LQG.Kinematics.KS.QSDPositiveIntrinsicMetric
