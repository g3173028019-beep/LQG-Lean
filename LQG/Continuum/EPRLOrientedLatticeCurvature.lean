import LQG.Continuum.EPRLNonabelianCurvedCut

/-! Finite native data for a spin-summed and orientation-resolved six-cell
curved EPRL sample. The Lorentzian stationary-phase lift is analytical. -/
namespace LQG.Continuum.EPRLOrientedLatticeCurvature
open LQG.Continuum.EPRLThreeClampReggeConcentration (X inner symDet)
open LQG.Continuum.EPRLFixedMarkComplexLift (Cell allSub)
open LQG.Continuum.EPRLNonabelianCurvedCut (half foam inc det4 ch sh)

def loc : Nat → X
  | 0 => ⟨0,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨0,0,0,1⟩
  | 4 => ⟨1/2,-1,1,1/4⟩
  | 5 => ⟨4/5,1,-1,1/4⟩
  | _ => ⟨1/512,1/64,1/64,1/2⟩
def edge (i j : Nat) : X :=
  let a:=loc i
  let b:=loc j
  ⟨b.t-a.t,b.x-a.x,b.y-a.y,b.z-a.z⟩
def g4 : Cell → Rat
  | [i,j,k,l,n] => -(det4 (edge i j) (edge i k) (edge i l) (edge i n))^2
  | _ => 0
def g3 : Cell → Rat
  | [i,j,k,l] =>
    let a:=edge i j
    let b:=edge i k
    let c:=edge i l
    symDet (inner a a) (inner b b) (inner c c) (inner a b) (inner a c) (inner b c)
  | _ => 0
def g2 : Cell → Rat
  | [i,j,k] =>
    let a:=edge i j
    let b:=edge i k
    inner a a*inner b b-(inner a b)^2
  | _ => 0
def privSq (s f u w : Cell) := -(g4 s)*g2 f/(g3 u*g3 w)
def sL := privSq [0,2,3,4,6] [3,4,6] [0,3,4,6] [2,3,4,6]
def sM := privSq [0,1,2,3,6] [1,2,6] [0,1,2,6] [1,2,3,6]
def sR := privSq [0,1,3,5,6] [3,5,6] [0,3,5,6] [1,3,5,6]

theorem actualGeometricSample :
    ((half 6).map g4)=[-25/262144,-1/262144,-1369/6553600] ∧
    ((allSub (half 6) 4).all fun t => decide (0<g3 t))=true ∧
    g3 [0,2,3,4]=3/4 ∧ g3 [0,1,2,3]=1 ∧ g3 [0,1,3,5]=9/25 ∧
    g2 [0,2,3]=1 ∧ g2 [0,1,3]=1 := by decide +kernel

theorem truePrivateWedges :
    0<sL ∧ sL<1/3 ∧ 0<sM ∧ sM<1/3 ∧ 1/3<sR ∧ sR<16/9 ∧
    sL=46069375/159939234 ∧ sM=377086/3774619395 ∧ sR=49108591399/36041566626 :=
  by decide +kernel

def tags (k : Nat) : List Cell := [[3,4,k],[1,2,k],[3,5,k]]
theorem sixGenuinePrivateFaces :
    ((tags 6 ++ tags 7).map fun f => (foam.filter fun s => inc f s).length) =
      [1,1,1,1,1,1] := by decide +kernel

def frameCount (v w f : Nat) := 44*v+5*w+f
def prefactorPower (v w f : Nat) := 10*v+4*w+2*f
theorem originalPowers :
    frameCount 6 7 2=301 ∧ prefactorPower 6 7 2=92 ∧
    2*prefactorPower 6 7 2+117=frameCount 6 7 2 ∧
    2*prefactorPower 4 4 1+81=frameCount 4 4 1 := by decide +kernel

theorem resonantMetric :
    ch (1/2)+sh (1/2)=3 ∧ ch (4/5)+sh (4/5)=9 ∧
    (2-4*(1/g3 [0,2,3,4]-1)*(1/g3 [0,1,3,5]-1):Rat)= -10/27 ∧
    (sh (1/2)*sh (4/5):Rat)=160/27 := by decide +kernel

end LQG.Continuum.EPRLOrientedLatticeCurvature
