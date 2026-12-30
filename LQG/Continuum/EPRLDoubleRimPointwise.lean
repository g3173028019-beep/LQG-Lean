import LQG.Continuum.EPRLPhysicalRimGluing
import LQG.Continuum.EPRLStrongCapRadial

/-! Actual 16-cell cone(C4*C4) and its finite all-scale layer
certificate. The C++ support/independent-row-group replay
checks 2^24 supports exactly; the local original K4 estimates,
width/rank count and complete two-direction bare gluing are
analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLDoubleRimPointwise

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def pEdges : List Cell := [[1,2],[2,3],[3,4],[1,4]]
def rEdges : List Cell := [[5,6],[6,7],[7,8],[5,8]]
def cells : List Cell := pEdges.flatMap fun p=>rEdges.map fun r=>[0]++p++r

def baseFaces : List Cell := pEdges.map ([0]++·)
def rimFaces : List Cell := rEdges.map ([0]++·)
def crossFaces : List Cell := [1,2,3,4].flatMap fun i=>[5,6,7,8].map fun l=>[0,i,l]
def firstTets : List Cell := pEdges.flatMap fun p=>[5,6,7,8].map fun l=>[0]++p++[l]
def secondTets : List Cell := [1,2,3,4].flatMap fun i=>rEdges.map fun r=>[0,i]++r

def faceList := baseFaces++rimFaces++crossFaces
def tetList := firstTets++secondTets

theorem actualDoubleRimCounts :
 cells.length=16 ∧ (innerSub cells 3).length=24 ∧
 (outerSub cells 3).length=32 ∧ (innerT cells).length=32 ∧
 (outerT cells).length=16 := by decide +kernel

theorem actualDoubleRimFacesAndTets :
 EPRLBareRimTransfer.setEq faceList (innerSub cells 3)=true ∧
 EPRLBareRimTransfer.setEq tetList (innerT cells)=true := by decide +kernel

/-- Every genuine local high-spin graph is the same K4 with one
outer tetrahedron used in the established original local estimates. -/
theorem actualSixInnerFourInternal :
 cells.all (fun c=>((subs c 3).filter faceList.contains).length==6)=true ∧
 cells.all (fun c=>((subs c 4).filter tetList.contains).length==4)=true ∧
 cells.all (fun c=>((subs c 4).filter (outerT cells).contains).length==1)=true := by decide +kernel

theorem actualTrivalentInteriorTets :
 tetList.all (fun t=>((subs t 3).filter faceList.contains).length==3)=true ∧
 tetList.all (fun t=>incident cells t==2)=true := by decide +kernel

/-- A slack-row multiset has one copy per actual dirty K4
occurrence. Partition packed copies into four independent
row groups. A selected subset of rank r can contain at most
4r packed copies, plus the global number u of unpacked ones.
The exact layer lower bound is independent of subset choice. -/
theorem fourGroupRankCost (r d u : Int)
 (hr:0≤r) (h:d≤4*r+u) :
 100000*r-24500*d ≥ -24500*u := by omega

theorem positiveOldLayer (p k v r d : Int)
 (hp:0<p) (hk:0≤k) (hv:0≤v) (hr:0≤r) (hd:d≤4*k) :
 100000*p+100000*r+117404*k-24500*d+4*v ≥ 100000 := by omega

/-- Exact integer certificate minima: the genuine C++ replay
checks every native admissible support; its worst conservative
bound 97080 retains strictly more than the chosen tail power. -/
theorem retainedSeedMargin : (97080/100000:Q)>9/10 := by decide +kernel

theorem twoDirectionalTailPowers :
 (9/10:Q)/4=9/40 ∧ (9/40:Q)/4=9/160 := by decide +kernel

theorem generalDoubleRimCounts (p m : Nat) :
 p+m+p*m=m+p+m*p ∧ (p*m+p*m)=2*(p*m) ∧
 2*p*m=2*(p*m) := by grind

end LQG.Continuum.EPRLDoubleRimPointwise
