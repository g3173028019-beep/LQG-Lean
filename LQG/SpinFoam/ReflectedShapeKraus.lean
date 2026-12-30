import LQG.SpinFoam.SeparatedPathCoverReturn

/- Exact 6-cell complementary shape components obtained by one real
   center-center side and its image. The actual Kraus decomposition and
   Hilbert-Schmidt Perron/negative-gap claims are analytical. -/
namespace LQG.SpinFoam.ReflectedShapeKraus
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.SeparatedPathCoverReturn

def connector : Edge := (2,3)
def activeNew : List Edge := active ++ [connector,compEdge connector]
def inactiveNew : List Edge := allEdges.filter (fun e => !activeNew.contains e)

def repsNew : List (List Face) := [
  [(1,9,11),(8,9,11),(1,9,13)],
  [(2,3,7),(2,6,7),(1,3,7),(2,3,11),(2,10,11),(1,3,11)],
  [(1,5,7),(1,5,13),(4,5,7)] ]
def components : List (List Face) := repsNew ++ repsNew.map (List.map compFace)
def onComp (c : List Face) (e : Edge) : Bool :=
  (c.filter (containsEdge e)).length==2
def innerEdges (c : List Face) : List Edge := activeNew.filter (onComp c)
def newDegree (t : Face) : Nat := (activeNew.filter (fun e => containsEdge e t)).length
def growInactive (vs : List Nat) : List Nat :=
  nodes.filter (fun x => vs.contains x ||
    inactiveNew.any (fun e => (e.1==x && vs.contains e.2) ||
                              (e.2==x && vs.contains e.1)))

set_option maxHeartbeats 1200000 in
theorem exactReflectedComponents :
    (components.map List.length)=[3,6,3,3,6,3] ∧
    components.flatten.length=24 ∧ components.flatten.eraseDups.length=24 ∧
    allFaces.all (fun t => components.flatten.contains t)=true ∧
    activeNew.length=18 ∧ activeNew.eraseDups.length=18 ∧ inactiveNew.length=18 ∧
    activeNew.all (fun e => activeNew.contains (compEdge e) &&
      (components.filter (fun c => onComp c e)).length==1)=true ∧
    components.all (fun c => (innerEdges c).length+1==c.length)=true ∧
    (List.range 13).foldl (fun vs _ => growInactive vs) [1]=nodes ∧
    shared (2,3,7) (2,3,11)=[connector] ∧
    (allFaces.filter (fun t => newDegree t==1)).length=16 ∧
    (allFaces.filter (fun t => newDegree t==2)).length=4 ∧
    (allFaces.filter (fun t => newDegree t==3)).length=4 := by decide +kernel

theorem componentParityAndPositiveFloor :
    (3+(3*3-2*2))%2=0 ∧ (6+(3*6-2*5))%2=0 ∧
    8*5+2*10+2*13=2*43 ∧ 18/2=9 ∧ 43-9=34 ∧ 2*34=68 := by decide

theorem bandwidthExponents :
    16*5+4*7+4*8=2*70 ∧ 16*5/2+4-14=30 ∧
    70-18=52 ∧ 30-1=29 ∧ 29-1=28 ∧
    68-52=16 ∧ 28*4=7*16 ∧ 4*4+12=28 := by decide

theorem strictSmallFourth (a b c s : Int)
    (hs : 0<s) (ha : s<a+b-c) (hb : s<a+c-b) (hc : s<b+c-a) :
    a-b < c-s ∧ b-a < c-s ∧ c+s<a+b := by omega

theorem negativeSpectralGap (rho tau amin lam : Int)
    (hpos : tau+amin<=rho) (hneg : -tau+amin<=lam) :
    -rho+2*amin<=lam := by omega

#print axioms exactReflectedComponents
end LQG.SpinFoam.ReflectedShapeKraus
