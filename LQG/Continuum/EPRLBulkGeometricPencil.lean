import Init.Grind

/-! Native full-rank local area map for the 24 simplices in the genuine
spacelike-tetra Lorentzian tilted Freudenthal lattice. The interior
stationary-branch nonmetric damping proof uses all of these ranks,
not a rank fitted on independent metric sources. -/
namespace LQG.Continuum.EPRLBulkGeometricPencil

abbrev Mat := List (List Int)
abbrev Cert := List (Nat × Int)
def ed : List (Nat × Nat) :=
 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def tr : List (Nat × Nat × Nat) :=
 [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),
  (1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def bm (m i : Nat) : Int := Int.ofNat ((m / 2^i) % 2)
/-- 324 times the squared signed interval in the exact native frame. -/
def sq (m : Nat) : Int :=
 let a:=bm m 0; let b:=bm m 1; let c:=bm m 2; let d:=bm m 3
 1024*((b-3*a)^2+(c-5*a)^2+(d-7*a)^2)-81*a

def vertices (s : List Nat) : List Nat :=
 s.foldl (fun u i=>u++[u.getLast!+2^i]) [0]

def areaJac (s : List Nat) : Mat :=
 let u:=vertices s
 let ds:=fun a b=>sq (u[b]!-u[a]!)
 tr.map fun (a,b,c)=>
  ed.map fun (i,j)=>
    if (i==a || i==b || i==c) && (j==a || j==b || j==c) then
      ds a b+ds a c+ds b c-2*ds i j
    else 0

/-- Each pivot is inverted in the prime field of order 1009.
The row-swap index and reciprocal are separately checked. -/
def eliminate : Mat → Cert → Bool
 | [],[]=>true
 | [],_=>false
 | _,[]=>false
 | A,(k,v)::c=>
   if k<A.length then
     let B:=(A.set 0 A[k]!).set k A[0]!
     let r:=B.head!
     r.head!*v%1009==1 &&
       eliminate
        (B.tail.map fun t=>t.tail.zipWith (fun a b=>(a-t.head!*v*b)%1009) r.tail)
        c
   else false

def certificates : List (List Nat × Cert) := [
 ([0, 1, 2, 3],[(0,824),(0,71),(0,103),(0,118),(0,200),(0,614),(0,115),(0,824),(0,826),(0,657)]),
 ([0, 1, 3, 2],[(0,824),(0,810),(0,648),(0,185),(0,399),(0,358),(0,115),(0,824),(0,469),(0,282)]),
 ([0, 2, 1, 3],[(0,412),(0,287),(0,103),(0,533),(0,633),(0,1003),(0,317),(0,824),(0,104),(0,188)]),
 ([0, 2, 3, 1],[(0,412),(0,374),(0,675),(0,319),(0,819),(0,597),(0,317),(0,824),(0,711),(0,819)]),
 ([0, 3, 1, 2],[(0,611),(0,609),(0,648),(0,768),(0,333),(0,621),(0,48),(0,824),(0,686),(0,153)]),
 ([0, 3, 2, 1],[(0,611),(0,689),(0,675),(0,43),(0,894),(0,853),(0,48),(0,824),(0,471),(0,777)]),
 ([1, 0, 2, 3],[(0,876),(0,879),(0,93),(0,153),(0,704),(0,816),(0,153),(0,755),(0,740),(0,251)]),
 ([1, 0, 3, 2],[(0,876),(0,674),(0,518),(0,93),(0,175),(0,54),(0,93),(0,341),(0,132),(0,270)]),
 ([1, 2, 0, 3],[(0,370),(2,591),(1,796),(0,796),(0,377),(0,563),(0,144),(0,928),(0,288),(0,204)]),
 ([1, 2, 3, 0],[(0,370),(2,370),(3,209),(1,803),(0,824),(0,876),(0,359),(0,116),(0,434),(0,700)]),
 ([1, 3, 0, 2],[(0,370),(2,101),(1,796),(0,796),(0,18),(0,34),(0,422),(0,553),(0,64),(0,503)]),
 ([1, 3, 2, 0],[(0,370),(2,370),(3,209),(1,37),(0,824),(0,876),(0,359),(0,643),(0,283),(0,153)]),
 ([2, 0, 1, 3],[(0,700),(0,834),(0,533),(0,624),(0,557),(0,513),(0,624),(0,126),(0,428),(0,43)]),
 ([2, 0, 3, 1],[(0,700),(0,885),(0,858),(0,942),(0,813),(0,402),(0,942),(0,119),(0,703),(0,980)]),
 ([2, 1, 0, 3],[(0,370),(2,591),(1,74),(0,74),(0,584),(0,546),(0,937),(0,179),(0,561),(0,361)]),
 ([2, 1, 3, 0],[(0,370),(2,370),(3,209),(1,803),(0,824),(0,855),(0,499),(0,885),(0,750),(0,332)]),
 ([2, 3, 0, 1],[(0,370),(2,787),(1,74),(0,74),(0,784),(0,930),(0,587),(0,569),(0,364),(0,578)]),
 ([2, 3, 1, 0],[(0,370),(2,370),(3,209),(1,199),(0,824),(0,855),(0,499),(0,470),(0,754),(0,945)]),
 ([3, 0, 1, 2],[(0,111),(0,394),(0,253),(0,50),(0,408),(0,700),(0,50),(0,373),(0,985),(0,114)]),
 ([3, 0, 2, 1],[(0,111),(0,472),(0,53),(0,14),(0,387),(0,164),(0,14),(0,6),(0,76),(0,263)]),
 ([3, 1, 0, 2],[(0,370),(2,101),(1,197),(0,197),(0,126),(0,227),(0,108),(0,61),(0,539),(0,346)]),
 ([3, 1, 2, 0],[(0,370),(2,370),(3,209),(1,37),(0,824),(0,700),(0,882),(0,349),(0,947),(0,80)]),
 ([3, 2, 0, 1],[(0,370),(2,787),(1,197),(0,197),(0,32),(0,519),(0,595),(0,29),(0,154),(0,93)]),
 ([3, 2, 1, 0],[(0,370),(2,370),(3,209),(1,199),(0,824),(0,700),(0,882),(0,638),(0,961),(0,739)])
 ]

theorem allNativeAreaJacobians :
    certificates.length=24 ∧
    (certificates.map Prod.fst).eraseDups.length=24 ∧
    certificates.all (fun (s,v)=> s.length==4 && s.eraseDups.length==4 &&
      s.all (·<4) && eliminate (areaJac s) v)=true := by decide +kernel

theorem properCellVolume : (1/2:Rat)*(16/9)^3=2048/729 := by decide +kernel

/-- Ordered disjoint nonempty block types (increments of a face)
are the surjections onto k labels with a separate unused-axis label. -/
def ontoCount (k : Nat) :=
 ((List.range ((k+1)^4)).filter fun n=>
   (List.range k).all fun j=>
     (List.range 4).any fun i=>(n/(k+1)^i)%(k+1)==j+1).length

theorem physicalTypeCounts :
    ontoCount 1=15 ∧ ontoCount 2=50 ∧ ontoCount 3=60 ∧ ontoCount 4=24 :=
  by decide +kernel

theorem nativeRealCoordinateCount :
    50+60*5=350 ∧ 350-15=335 ∧ 335+5=340 := by decide +kernel

end LQG.Continuum.EPRLBulkGeometricPencil
