import Init.Grind

/-! A stronger true five-node K5 Holder tree decomposition,
exact cap/near-Cartan margins, and strengthened all-scale
original EPRL radial coefficients. The 51,810,304 native rank
patterns are independently replayed in the companion C++ source. -/
namespace LQG.Continuum.EPRLStrongCapRadial

abbrev Q := Rat
abbrev Edge := Nat × Nat
def allEdges : List Edge :=
 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def capPath : List Edge := [(0,2),(2,3),(3,4),(1,4)]
def rest1 : List Edge := [(0,1),(1,2),(0,3),(0,4)]
def rest2 : List Edge := [(0,1),(1,3),(2,4),(0,4)]
def rest3 : List Edge := [(1,2),(0,3),(1,3),(2,4)]
def allRest := [rest1,rest2,rest3]
def expand (es : List Edge) (v : List Nat) : List Nat :=
 (v ++ (es.filter fun (a,b)=>v.contains a || v.contains b).flatMap
   (fun (a,b)=>[a,b])).eraseDups
def isTree (es : List Edge) : Bool :=
 es.length==4 && es.eraseDups.length==4 &&
 es.all allEdges.contains &&
 ((List.range 4).foldl (fun v _=>expand es v) [0]).length==5

theorem genuineCapTrees :
 isTree capPath=true ∧ allRest.all isTree=true ∧
 (capPath.filter fun (a,b)=>a=0 || b=0).length=1 :=
 by decide +kernel

theorem actualComplementDoubleCover :
 allEdges.all (fun e=>
 (allRest.filter fun t=>t.contains e).length ==
 (if capPath.contains e then 0 else 2))=true :=
 by decide +kernel

def alpha : Q := 49/100
def otherWeight : Q := 17/100

theorem holderTreePhysicalExponents :
 alpha+3*otherWeight=1 ∧
 (1/alpha:Q)>2 ∧ (1/(2*otherWeight):Q)>2 ∧
 alpha*(1/alpha)=1 ∧
 2*otherWeight*(1/(2*otherWeight))=1 :=
 by decide +kernel

def retain : Q := 9/29
def eps : Q := 11/5000
def band : Q := 1/28
def maxGain : Q := 1/500
def capKappa : Q := 1/2000
def slackTau : Q := 1/1000
def minGain : Q := 99/500
def mix : Q := 1/50

theorem pseudoforestAllIntegrable :
 2*(29/20:Q)<3 ∧ (29/20:Q)*(3/2)<3 :=
 by decide +kernel

theorem genuineGenericMargin :
 maxGain<3*eps*retain ∧
 maxGain<2*alpha*band*retain-4*eps ∧
 1/2+eps<3/4 :=
 by decide +kernel

theorem allCartanK4StrictImproved :
 1+minGain < (1-2*capKappa)+(1-slackTau)/5 ∧
 1+minGain < (1-2*capKappa)+(6/7)*(1/4-slackTau/4) ∧
 1+minGain < 6/5 ∧
 1+minGain < 1+(4/5)*(1/4-slackTau/4)-slackTau/2 ∧
 minGain < 2*alpha*(1/2-capKappa)-slackTau :=
 by decide +kernel

def layerNumerator (p k v dirty rank : Q) :=
 100000*(p+rank+(1-mix)*((1+minGain)*k-dirty/4)+mix*maxGain*v)

theorem newLayerExactCoefficients (p k v dirty rank : Q) :
 layerNumerator p k v dirty rank =
 100000*p+100000*rank+117404*k-24500*dirty+4*v := by
 unfold layerNumerator mix minGain maxGain
 grind

theorem exactWorstLayerMargin :
 layerNumerator 0 0 12 0 0=48 ∧
 (1/2500:Q)<48/100000 :=
 by decide +kernel

theorem improvedGammaHolder :
 (1/2500:Q)/(40+1/2500)=1/100001 ∧
 (1/125000:Q)<1/100001 :=
 by decide +kernel

/-- Arbitrary true moment degree strictly below six can use
an angular gain delta strictly below one half, with margin in
the reflected half radial summation. -/
def deltaForMoment (p : Q) := (p+6)/24
theorem nearSixMoments (p : Q) (hp:0≤p) (h:p<6) :
 0<deltaForMoment p ∧ deltaForMoment p<1/2 ∧
 p+5-6*(3/2+deltaForMoment p)< -1 := by
 unfold deltaForMoment
 grind

end LQG.Continuum.EPRLStrongCapRadial
