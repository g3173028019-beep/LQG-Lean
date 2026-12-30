import LQG.Continuum.EPRLCurvedInternalHinge

/-! Two genuine unmeasured inner faces on one native double. The three cut
volumes resolve a noncommuting pair of metric holonomies, not generators
on an independently quantized connection. -/
namespace LQG.Continuum.EPRLNonabelianCurvedCut
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLThreeClampReggeConcentration (X inner symDet)

def half (k : Nat) : List Cell :=
  [[0,2,3,4,k],[0,1,2,3,k],[0,1,3,5,k]]
def foam := half 6 ++ half 7
def tags : List Cell := [[3,4,6],[1,2,6],[3,5,6]]
def inc (f s : Cell) := f.all s.contains
set_option maxRecDepth 16384 in
theorem unmeasured :
    (innerSub foam 3).length=2 ∧ (innerSub foam 3).contains [0,2,3]=true ∧
    (innerSub foam 3).contains [0,1,3]=true ∧ (innerSub foam 2).isEmpty=true ∧
    (innerT foam).length=7 ∧ (outerT foam).length=16 ∧
    tags.all (outerSub foam 3).contains=true ∧
    ((half 6).map fun s => tags.map fun f => inc f s)=
      [[true,false,false],[false,true,false],[false,false,true]] := by decide +kernel

def loc : Nat → X
  | 0 => ⟨0,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨0,0,0,1⟩
  | 4 => ⟨1/2,-1,1/4,1/4⟩
  | 5 => ⟨3/5,1/4,-1,1/4⟩
  | _ => ⟨1/32,1/5,1/6,1/7⟩
def edge (i j : Nat) : X :=
  let a := loc i
  let b := loc j
  ⟨b.t-a.t,b.x-a.x,b.y-a.y,b.z-a.z⟩
def spaceDet (a b c : X) :=
  a.x*(b.y*c.z-b.z*c.y)-b.x*(a.y*c.z-a.z*c.y)+c.x*(a.y*b.z-a.z*b.y)
def det4 (a b c d : X) :=
  a.t*spaceDet b c d-b.t*spaceDet a c d+c.t*spaceDet a b d-d.t*spaceDet a b c
def gram4 : Cell → Rat
  | [i,j,k,l,n] => -(det4 (edge i j) (edge i k) (edge i l) (edge i n))^2
  | _ => 0
def gram3 : Cell → Rat
  | [i,j,k,l] =>
    let a:=edge i j
    let b:=edge i k
    let c:=edge i l
    symDet (inner a a) (inner b b) (inner c c) (inner a b) (inner a c) (inner b c)
  | _ => 0
def a : Rat := 1/2
def b : Rat := 3/5
theorem nondegenerateCells :
    ((half 6).map gram4)=[-441/25600,-1/1024,-441/25600] ∧
    ((allSub (half 6) 4).all fun s => decide (0<gram3 s))=true ∧
    gram3 [0,1,2,3]=1 ∧ gram3 [0,2,3,4]=1-a^2 ∧ gram3 [0,1,3,5]=1-b^2 :=
  by decide +kernel

structure R3 where
  t : Rat
  x : Rat
  y : Rat
structure M3 where
  u : R3
  v : R3
  w : R3
def row (i : R3) (m : M3) : R3 :=
  ⟨i.t*m.u.t+i.x*m.v.t+i.y*m.w.t,i.t*m.u.x+i.x*m.v.x+i.y*m.w.x,
   i.t*m.u.y+i.x*m.v.y+i.y*m.w.y⟩
def mul (p q : M3) : M3 := ⟨row p.u q,row p.v q,row p.w q⟩
def ch (r : Rat) := (1+r^2)/(1-r^2)
def sh (r : Rat) := 2*r/(1-r^2)
def bx (r : Rat) : M3 := ⟨⟨ch r,sh r,0⟩,⟨sh r,ch r,0⟩,⟨0,0,1⟩⟩
def byy (r : Rat) : M3 := ⟨⟨ch r,0,sh r⟩,⟨0,1,0⟩,⟨sh r,0,ch r⟩⟩
def comm := mul (mul (mul (bx a) (byy b)) (bx (-a))) (byy (-b))
def spinorTrace :=
  2-4*(gram3 [0,1,2,3]/gram3 [0,2,3,4]-1)*(gram3 [0,1,2,3]/gram3 [0,1,3,5]-1)
theorem actualVolumeCommutator :
    ((mul (bx a) (byy b)).v.y-(mul (byy b) (bx a)).v.y)=sh a*sh b ∧
    sh a*sh b=5/2 ∧ ch a+sh a=3 ∧ ch b+sh b=4 ∧ spinorTrace=5/4 ∧
    comm.u.t+comm.v.x+comm.w.y+1=spinorTrace^2 ∧ spinorTrace<2 := by decide +kernel

end LQG.Continuum.EPRLNonabelianCurvedCut
