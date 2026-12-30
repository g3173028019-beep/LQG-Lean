import LQG.Kinematics.KSQSDOneStarPositiveSpectralWitness
import Std.Tactic

/-! Complete genuine first current of the fixed-area tetrahedral shape
Phi=G01+G23-G02-G13. Spin recoil of OLD representations and true NEW
endpoint rotations are both retained. Differentiating a simplified
K formula after setting the regular old volume flow B to zero is wrong. -/
namespace LQG.Kinematics.KS.QSDIntrinsicShapeSymbol
open LQG.Kinematics.KS.QSDFullTetraAngularSymbol
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
set_option maxRecDepth 6000

def stretch (u : V) : V := ⟨4*u.x,-2*u.y,-2*u.z⟩
def halfGradient : Nat → V
  | 0=>⟨0,1,1⟩ | 1=>⟨0,-1,1⟩ | 2=>⟨0,1,-1⟩ | _=>⟨0,-1,-1⟩
def face : Nat → V
  | 0=>⟨-1,-1,1⟩ | 1=>⟨1,1,1⟩ | 2=>⟨1,-1,-1⟩ | _=>⟨-1,1,-1⟩
theorem actual_gram_orbit :
    (List.range 4).all (fun i=>cross (face i) (times 2 (halfGradient i)) == stretch (face i))=true := by decide

/-- First-order jets on the exact determinant-preserving stretched-F
curve. Its V=2 is constant; P=2F^(-transpose) has derivative -S P. -/
abbrev JV := V × V
abbrev JM := M × M
abbrev JN := Int × Int
def ja (x y : JV) : JV := (plus x.1 y.1,plus x.2 y.2)
def js (x y : JV) : JV := (minus x.1 y.1,minus x.2 y.2)
def jk (c : Int) (x : JV) : JV := (times c x.1,times c x.2)
def jd (x y : JV) : JN := (dot x.1 y.1,dot x.2 y.1+dot x.1 y.2)
def jx (x y : JV) : JV := (cross x.1 y.1,plus (cross x.2 y.1) (cross x.1 y.2))
def ji (x : JV) (i : Nat) : JN := (atv x.1 i,atv x.2 i)
def jscl (c : JN) (x : JV) : JV :=
  (times c.1 x.1,plus (times c.2 x.1) (times c.1 x.2))
def jc (x : JM) (n : Nat) : JV := (col x.1 n,col x.2 n)
def jcols (f : Nat→JV) : JM := (cols (fun n=>(f n).1),cols (fun n=>(f n).2))
def jmul (a : JM) (x : JV) : JV :=
  (timesv a.1 x.1,plus (timesv a.2 x.1) (timesv a.1 x.2))
def jtrans (a : JM) (x : JV) : JV :=
  (transv a.1 x.1,plus (transv a.2 x.1) (transv a.1 x.2))
def FF : JM := (F,cols (fun c=>stretch (col F c)))
def PP : JM := (P,cols (fun c=>times (-1) (stretch (col P c))))
def QQ (r c : Nat) : JM := jcols fun n=>
  js (jscl (ji (jc PP c) r) (jc PP n))
    (jk 2 (jscl (ji (jc PP n) r) (jc PP c)))
def jh4 (r c : Nat) : JM := jcols fun n=>
  jk (-1) (jscl (ji (jc PP n) r) (jc PP c))

/-- Mixed derivative d/dt d/dF_rc k (times 64). The two indicated
B terms have zero value but generally NONZERO derivative at the base. -/
def mixedk (w h r c : Nat) : JN := Id.run do
  let (i,j,x):=wedge w
  let a:=jmul PP (x,z)
  let d:=fun n=>jmul PP (b4 n,z)
  let dd:=fun n=>jmul (QQ r c) (b4 n,z)
  let da:=jmul (QQ r c) (x,z)
  if h==0 then
    let p:=jd (js (dd i) (dd j)) a; let q:=jd (js (d i) (d j)) da
    return (p.1+q.1,p.2+q.2)
  let B:=jcols fun n=>jx (jc FF n) (d (n+1))
  let db:=jcols fun n=>ja (jk 4 (jx ((if n==c then unit r else z),z) (d (n+1))))
      (jx (jc FF n) (dd (n+1)))
  let v:=ja (jk 2 (jmul (jh4 r c) (jtrans B a)))
    (ja (jmul PP (jtrans db a)) (ja (jmul PP (jtrans B da))
      (ja (jx da (ja (d i) (d j))) (jx a (ja (dd i) (dd j))))))
  return ji v (h-1)

def mtable : Array M := #[
  ⟨⟨6,0,0⟩,⟨6,0,6⟩,⟨0,0,6⟩⟩,
  ⟨⟨0,15,0⟩,⟨0,9,6⟩,⟨0,6,6⟩⟩,
  ⟨⟨-9,6,0⟩,⟨-6,0,0⟩,⟨-3,6,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨-3,-6,0⟩,⟨-3,-6,0⟩⟩,
  ⟨⟨-6,6,0⟩,⟨-6,0,0⟩,⟨0,6,0⟩⟩,
  ⟨⟨0,-6,-9⟩,⟨0,0,-15⟩,⟨0,-6,-6⟩⟩,
  ⟨⟨3,0,-6⟩,⟨0,0,0⟩,⟨3,0,-6⟩⟩,
  ⟨⟨6,0,0⟩,⟨9,0,6⟩,⟨3,0,6⟩⟩,
  ⟨⟨0,-6,0⟩,⟨0,0,-6⟩,⟨0,-6,-6⟩⟩,
  ⟨⟨0,-9,9⟩,⟨0,-9,9⟩,⟨0,0,0⟩⟩,
  ⟨⟨6,-6,6⟩,⟨6,0,0⟩,⟨0,-6,6⟩⟩,
  ⟨⟨-6,0,0⟩,⟨-6,6,-6⟩,⟨0,6,-6⟩⟩,
  ⟨⟨0,-6,0⟩,⟨0,0,-6⟩,⟨0,-6,-6⟩⟩,
  ⟨⟨0,9,9⟩,⟨0,9,9⟩,⟨0,0,0⟩⟩,
  ⟨⟨-6,6,6⟩,⟨-6,0,0⟩,⟨0,6,6⟩⟩,
  ⟨⟨-6,0,0⟩,⟨-6,-6,-6⟩,⟨0,-6,-6⟩⟩,
  ⟨⟨-6,6,0⟩,⟨-6,0,0⟩,⟨0,6,0⟩⟩,
  ⟨⟨0,6,-9⟩,⟨0,0,-3⟩,⟨0,6,6⟩⟩,
  ⟨⟨-3,0,-6⟩,⟨0,0,0⟩,⟨-3,0,-6⟩⟩,
  ⟨⟨6,0,0⟩,⟨3,0,6⟩,⟨-3,0,6⟩⟩,
  ⟨⟨6,0,0⟩,⟨6,0,6⟩,⟨0,0,6⟩⟩,
  ⟨⟨0,3,0⟩,⟨0,9,-6⟩,⟨0,-6,-6⟩⟩,
  ⟨⟨-3,6,0⟩,⟨-6,0,0⟩,⟨3,6,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨3,-6,0⟩,⟨3,-6,0⟩⟩
]
def dg (a : Nat) := mtable.getD a ⟨z,z,z⟩
theorem exact_second_magnetic_derivatives :
    (List.range 24).all (fun a=>(List.range 3).all (fun row=>(List.range 3).all
      (fun c=>(mixedk (a/4) (a%4) row c).2 == 16 * atv (col (dg a) c) row)))=true := by decide +kernel

def tri (a b d : M) :=
  det a.a b.b d.c + det a.b b.c d.a + det a.c b.a d.b -
  det a.a b.c d.b - det a.b b.a d.c - det a.c b.b d.a

def charge (i j : Nat) (v : V) (sg : Int) : Int := Id.run do
  if i==0 then return if j==0 then 0 else -sg*atv v (j-1)
  if j==0 then return sg*atv v (i-1)
  return atv (cross v (unit (j-1))) (i-1)
def endA (a b : Nat) : Int := Id.run do
  if a/4 != b/4 then return 0
  let (i,j,_):=wedge (a/4)
  return charge (a%4) (b%4) (halfGradient i) 1+charge (a%4) (b%4) (halfGradient j) (-1)

def gShape : Array Int := #[-64,64,0,0,-64,-64,0,0,128,0,-64,-64,128,0,64,-64,-64,64,0,0,-64,-64,0,0]
def hShape : Array (Array Int) := #[
  #[56,-12,-24,0,-96,14,-4,14,48,-2,20,2,48,2,-20,2,-96,-14,4,14,56,16,-24,0],
  #[-12,128,84,0,-14,-148,-14,0,12,-34,-130,-76,12,34,130,-76,-14,148,14,0,-16,-120,64,0],
  #[-24,84,-136,0,14,0,18,152,6,-6,74,-130,6,6,-74,-130,14,0,-18,152,-24,-64,-128,0],
  #[0,0,0,-64,-4,14,4,18,-2,-2,-20,16,2,-2,-20,-16,4,14,4,-18,0,0,0,0],
  #[-96,-14,14,-4,56,12,0,-24,48,2,2,20,48,2,-2,20,56,-16,0,-24,-96,14,14,4],
  #[14,-148,0,14,12,128,0,-84,-12,-34,76,130,-12,-34,-76,130,16,-120,0,-64,14,148,0,-14],
  #[-4,-14,18,4,0,0,-64,0,-2,2,16,-20,2,-2,16,20,0,0,0,0,4,-14,-18,4],
  #[14,0,152,18,-24,-84,0,-136,6,6,-130,74,6,6,130,74,-24,64,0,-128,14,0,152,-18],
  #[48,12,6,-2,48,-12,-2,6,-112,0,-12,-12,-112,0,8,-8,48,12,-2,6,48,-12,6,-2],
  #[-2,-34,-6,-2,2,-34,2,6,0,128,0,0,0,0,0,0,-2,-34,-2,-6,2,-34,6,2],
  #[20,-130,74,-20,2,76,16,-130,-12,0,8,168,-8,0,-8,128,2,-76,16,-130,20,130,74,-20],
  #[2,-76,-130,16,20,130,-20,74,-12,0,168,8,-8,0,-128,8,20,-130,-20,74,2,76,-130,16],
  #[48,12,6,2,48,-12,2,6,-112,0,-8,-8,-112,0,12,-12,48,12,2,6,48,-12,6,2],
  #[2,34,6,-2,2,-34,-2,6,0,0,0,0,0,128,0,0,-2,-34,2,-6,-2,34,-6,2],
  #[-20,130,-74,-20,-2,-76,16,130,8,0,-8,-128,12,0,8,-168,-2,76,16,130,-20,-130,-74,-20],
  #[2,-76,-130,-16,20,130,20,74,-8,0,128,8,-12,0,-168,8,20,-130,20,74,2,76,-130,-16],
  #[-96,-14,14,4,56,16,0,-24,48,-2,2,20,48,-2,-2,20,56,-12,0,-24,-96,14,14,-4],
  #[-14,148,0,14,-16,-120,0,64,12,-34,-76,-130,12,-34,76,-130,-12,128,0,84,-14,-148,0,-14],
  #[4,14,-18,4,0,0,0,0,-2,-2,16,-20,2,2,16,20,0,0,-64,0,-4,14,18,4],
  #[14,0,152,-18,-24,-64,0,-128,6,-6,-130,74,6,-6,130,74,-24,84,0,-136,14,0,152,18],
  #[56,-16,-24,0,-96,14,4,14,48,2,20,2,48,-2,-20,2,-96,-14,-4,14,56,12,-24,0],
  #[16,-120,-64,0,14,148,-14,0,-12,-34,130,76,-12,34,-130,76,14,-148,14,0,12,128,-84,0],
  #[-24,64,-128,0,14,0,-18,152,6,6,74,-130,6,-6,-74,-130,14,0,18,152,-24,-84,-136,0],
  #[0,0,0,0,4,-14,4,-18,-2,2,-20,16,2,2,-20,-16,-4,-14,4,18,0,0,0,-64]
]
def trueH128 (a b : Nat) :=
  2*tri (dg a) (gx b) P+2*tri (gx a) (dg b) P+tri (gx a) (gx b) PP.2+
  2*sum 4 (fun k=>endA a (4*(a/4)+k)*mat tt (4*(a/4)+k) b+
                 mat tt a (4*(b/4)+k)*endA b (4*(b/4)+k))
theorem full_physical_gram_words :
    (List.range 24).all (fun a => val gShape a ==
      (if a%4==1 then -4 else 2)*val e a+
       sum 4 (fun k=>endA a (4*(a/4)+k)*val e (4*(a/4)+k)))=true ∧
    (List.range 24).all (fun a=>(List.range 24).all
      (fun b=>trueH128 a b==2*mat hShape a b))=true := by decide +kernel
end LQG.Kinematics.KS.QSDIntrinsicShapeSymbol
