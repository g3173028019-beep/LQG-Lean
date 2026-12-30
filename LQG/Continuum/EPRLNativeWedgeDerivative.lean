import LQG.Continuum.EPRLFixedAreaComplement
import LQG.Continuum.EPRLBulkGeometricPencil

namespace LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLBulkGeometricPencil
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil

structure Point where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, BEq, Repr, Inhabited

def pzero : Point := ⟨0,0,0,0⟩
def padd (p q : Point) : Point := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def pneg (p : Point) : Point := ⟨-p.a,-p.b,-p.c,-p.d⟩
def axis (k : Nat) : Point :=
  match k with
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | _ => ⟨0,0,0,1⟩
def maskPoint (m : Nat) : Point := ⟨bm m 0,bm m 1,bm m 2,bm m 3⟩
def intervalMask (p q : Point) : Nat :=
  (p.a-q.a).natAbs+2*(p.b-q.b).natAbs+4*(p.c-q.c).natAbs+8*(p.d-q.d).natAbs

structure V where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr, Inhabited

def vsub (p q : V) : V := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def vneg (p : V) : V := ⟨-p.a,-p.b,-p.c,-p.d⟩
def dot (p q : V) : Rat := p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d

/-- The actual tilted affine chart P, with the native background
metric diag(-1/4,256/81,256/81,256/81). -/
def pointChart (p : Point) : V := ⟨p.a,p.b-3*p.a,p.c-5*p.a,p.d-7*p.a⟩
def invMetric (q : V) : V := ⟨-4*q.a,(81/256)*q.b,(81/256)*q.c,(81/256)*q.d⟩
def metric (q : V) : V := ⟨-(1/4)*q.a,(256/81)*q.b,(256/81)*q.c,(256/81)*q.d⟩

/-- Exact covectors d(t_i) obtained from P^-1. -/
def primitiveCovector (i : Nat) : V :=
  match i with
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨3,1,0,0⟩
  | 2 => ⟨5,0,1,0⟩
  | _ => ⟨7,0,0,1⟩

/-- The native flag simplex barycentric gradients: λ0=1−t_first,
λ1=t_first−t_second, ..., λ4=t_last. -/
def bary (s : List Nat) (i : Nat) : V :=
  match i with
  | 0 => vneg (primitiveCovector s[0]!)
  | 4 => primitiveCovector s[3]!
  | _ => vsub (primitiveCovector s[i-1]!) (primitiveCovector s[i]!)

def det3 (a b c d e f g h i : Rat) : Rat :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def det4 (p q r s : V) : Rat :=
  p.a*det3 q.b r.b s.b q.c r.c s.c q.d r.d s.d -
  q.a*det3 p.b r.b s.b p.c r.c s.c p.d r.d s.d +
  r.a*det3 p.b q.b s.b p.c q.c s.c p.d q.d s.d -
  s.a*det3 p.b q.b r.b p.c q.c r.c p.d q.d r.d

structure Flag where
  order : List Nat
  vs : List Point
  deriving Repr, Inhabited

def flag (base : Point) (s : List Nat) : Flag :=
  ⟨s,s.foldl (fun vv i => vv ++ [padd vv.getLast! (axis i)]) [base]⟩
def nativeFlags : List Flag :=
  ((List.range 16).flatMap fun m =>
    certificates.map fun c => flag (pneg (maskPoint m)) c.1).filter
    (fun f => f.vs.contains pzero)
def faceVertices (a b : Nat) : List Point :=
  [pzero,maskPoint a,maskPoint (a+b)]

def faceFlags (a b : Nat) : List Flag :=
  nativeFlags.filter fun f => (faceVertices a b).all f.vs.contains

def otherVertices (a b : Nat) (f : Flag) : List Nat :=
  (List.range 5).filter (fun k => !(faceVertices a b).contains f.vs[k]!)

/-- Actual signed transverse wedge orientation. The extra vertices are
ordered to make the ambient oriented four-volume positive, exactly as
the cyclic physical hinge orientation in the archived construction. -/
def extraPair (a b : Nat) (f : Flag) : Nat × Nat :=
  let k := (otherVertices a b f)[0]!
  let l := (otherVertices a b f)[1]!
  if det4 (pointChart (maskPoint a)) (pointChart (maskPoint (a+b)))
      (pointChart f.vs[k]!) (pointChart f.vs[l]!) < 0 then (l,k) else (k,l)

/-- Contravariant conormals of the actual incoming/outgoing tetrahedra.
The incoming tetrahedron omits the second extra vertex, the outgoing
tetrahedron omits the first. Their scale is irrelevant to the ratio. -/
def conormals (a b : Nat) (f : Flag) : V × V :=
  let (k,l) := extraPair a b f
  (invMetric (bary f.order l),invMetric (bary f.order k))

def wedgeDen (a b : Nat) (f : Flag) : Rat :=
  let (p1,p2) := conormals a b f
  (2048/729) * det4 p2 p1 (pointChart (maskPoint a))
    (pointChart (maskPoint (a+b)))

/-- Exact normalized signed boost/deficit differential contracted with
the simplex metric differential of one independent squared edge.
That edge differential is -1/2(dλ_i⊗dλ_j+dλ_j⊗dλ_i). -/
def wedgeCoeff (a b : Nat) (f : Flag) (i j : Nat) : Rat :=
  let (p1,p2) := conormals a b f
  let a1 := -dot p1 (metric p1)
  let a2 := -dot p2 (metric p2)
  let k12 := -dot p1 (metric p2)
  let ni := bary f.order i
  let nj := bary f.order j
  let u1 := dot p1 ni
  let u2 := dot p2 ni
  let v1 := dot p1 nj
  let v2 := dot p2 nj
  (u1*v2+u2*v1-k12*(u1*v1/a1+u2*v2/a2))/(2*wedgeDen a b f)


/-! Integer evaluation of the exact rational stencil: P_i=256 g^-1 n_i.
Because the native volume factor is 2048/729, the common clearing
4096/729 cancels every remaining overall power of 256. -/
def psub (p q : Point) : Point := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def dotI (p q : Point) : Int := p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d
def det3I (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4I (p q r s : Point) : Int :=
  p.a*det3I q.b r.b s.b q.c r.c s.c q.d r.d s.d -
  q.a*det3I p.b r.b s.b p.c r.c s.c p.d r.d s.d +
  r.a*det3I p.b q.b s.b p.c q.c s.c p.d q.d s.d -
  s.a*det3I p.b q.b r.b p.c q.c r.c p.d q.d r.d
def pointChartI (p : Point) : Point := ⟨p.a,p.b-3*p.a,p.c-5*p.a,p.d-7*p.a⟩
def primitiveCovectorI (i : Nat) : Point :=
  match i with
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨3,1,0,0⟩
  | 2 => ⟨5,0,1,0⟩
  | _ => ⟨7,0,0,1⟩
def baryI (s : List Nat) (i : Nat) : Point :=
  match i with
  | 0 => pneg (primitiveCovectorI s[0]!)
  | 4 => primitiveCovectorI s[3]!
  | _ => psub (primitiveCovectorI s[i-1]!) (primitiveCovectorI s[i]!)
def invMetricI (q : Point) : Point := ⟨-1024*q.a,81*q.b,81*q.c,81*q.d⟩
def metricI (q : Point) : Point := ⟨-81*q.a,1024*q.b,1024*q.c,1024*q.d⟩

def extraPairI (a b : Nat) (f : Flag) : Nat × Nat :=
  let k := (otherVertices a b f)[0]!
  let l := (otherVertices a b f)[1]!
  if det4I (pointChartI (maskPoint a)) (pointChartI (maskPoint (a+b)))
      (pointChartI f.vs[k]!) (pointChartI f.vs[l]!) < 0 then (l,k) else (k,l)

structure WedgeI where
  p1 : Point
  p2 : Point
  A1 : Int
  A2 : Int
  K : Int
  den : Int

def wedgeDataI (a b : Nat) (f : Flag) : WedgeI :=
  let (k,l) := extraPairI a b f
  let n1 := baryI f.order l
  let n2 := baryI f.order k
  let p1 := invMetricI n1
  let p2 := invMetricI n2
  ⟨p1,p2,-dotI p1 n1,-dotI p2 n2,-dotI p2 n1,
    det4I p2 p1 (pointChartI (maskPoint a)) (pointChartI (maskPoint (a+b)))⟩

def clearedWedge (w : WedgeI) (ni nj : Point) : Rat :=
  let u1 := dotI w.p1 ni
  let u2 := dotI w.p2 ni
  let v1 := dotI w.p1 nj
  let v2 := dotI w.p2 nj
  let num := w.A1*w.A2*(u1*v2+u2*v1) -
    w.K*(w.A2*u1*v1+w.A1*u2*v2)
  let den := w.A1*w.A2*w.den
  (num : Rat)/(den : Rat)

def hingeGramI (a b : Nat) : Int :=
  let u := pointChartI (maskPoint a)
  let v := pointChartI (maskPoint (a+b))
  dotI u (metricI u)*dotI v (metricI v) - (dotI u (metricI v))^2

def modeMasks : List Nat := [5,9,10,11,13]

structure Term where
  mode : Nat
  phase : Point
  coeff : Rat
  deriving DecidableEq, Repr, Inhabited

def key (t : Term) : Nat :=
  ((((t.mode*3+(t.phase.a+1).toNat)*3+(t.phase.b+1).toNat)*3+
    (t.phase.c+1).toNat)*3+(t.phase.d+1).toNat)

def samePhase (t u : Term) : Bool := decide (t.mode=u.mode ∧ t.phase=u.phase)

def insertTerm (t : Term) : List Term → List Term
  | [] => [t]
  | u::us =>
    if samePhase t u then {u with coeff := t.coeff+u.coeff}::us
    else if key t < key u then t::u::us
    else u::insertTerm t us

def normalized (ts : List Term) : List Term :=
  (ts.foldr insertTerm []).filter (fun t => t.coeff != 0)

def wedgeTerms (a b : Nat) (f : Flag) : List Term :=
  let w := wedgeDataI a b f
  ed.flatMap fun (i,j) =>
    (List.range 5).filterMap fun k =>
      if intervalMask f.vs[i]! f.vs[j]! = modeMasks[k]! then
        some ⟨k,f.vs[i]!, clearedWedge w (baryI f.order i) (baryI f.order j)⟩
      else none

/-- Original normalized signed deficit stencil around the complete
native hinge star, with physical edge basepoint character phases. -/
def reconstructedRow (r : Nat × Nat) : List Term :=
  normalized ((faceFlags r.1 r.2).flatMap (wedgeTerms r.1 r.2))

/-- Independent archived expected row certificate. -/
def expectedRow : Nat × Nat → List Term
  | (1,4) => [⟨0,⟨0,0,0,0⟩,2⟩,⟨2,⟨0,-1,0,-1⟩,-1⟩,⟨2,⟨1,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,-1⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (1,8) => [⟨1,⟨0,0,0,0⟩,2⟩,⟨3,⟨0,-1,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,-1⟩,⟨4,⟨0,0,-1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (1,10) => [⟨0,⟨0,0,-1,0⟩,-1⟩,⟨1,⟨0,0,0,0⟩,-1⟩,⟨2,⟨1,0,0,0⟩,1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,0,-1,0⟩,1⟩]
  | (1,12) => [⟨0,⟨0,0,0,0⟩,-1⟩,⟨1,⟨0,0,0,0⟩,-1⟩,⟨2,⟨1,0,1,0⟩,1⟩,⟨3,⟨0,-1,0,0⟩,1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (2,1) => [⟨3,⟨0,0,0,-1⟩,-1⟩,⟨3,⟨0,0,0,0⟩,-1⟩]
  | (2,5) => [⟨0,⟨0,1,0,0⟩,1⟩,⟨1,⟨0,1,1,0⟩,1⟩,⟨2,⟨0,0,0,-1⟩,-1⟩,⟨3,⟨0,0,0,-1⟩,1⟩,⟨4,⟨0,1,0,0⟩,-1⟩]
  | (2,8) => [⟨0,⟨-1,0,-1,0⟩,-1⟩,⟨0,⟨0,1,0,1⟩,-1⟩,⟨2,⟨0,0,0,0⟩,2⟩,⟨3,⟨-1,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,-1⟩]
  | (2,9) => [⟨0,⟨0,1,0,1⟩,1⟩,⟨1,⟨0,1,0,0⟩,1⟩,⟨2,⟨0,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,1,0,0⟩,-1⟩]
  | (2,13) => [⟨0,⟨0,1,0,0⟩,-1⟩,⟨0,⟨0,1,0,1⟩,-1⟩,⟨1,⟨0,1,0,0⟩,-1⟩,⟨1,⟨0,1,1,0⟩,-1⟩,⟨4,⟨0,1,0,0⟩,2⟩]
  | (3,8) => [⟨0,⟨0,0,-1,0⟩,1⟩,⟨1,⟨0,1,0,0⟩,-1⟩,⟨2,⟨1,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,1,0,0⟩,1⟩]
  | (4,1) => [⟨0,⟨0,0,0,0⟩,2⟩,⟨2,⟨0,-1,0,-1⟩,-1⟩,⟨2,⟨1,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,-1⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (4,2) => [⟨1,⟨-1,0,0,-1⟩,-1⟩,⟨1,⟨0,1,1,0⟩,-1⟩]
  | (4,3) => [⟨0,⟨0,0,0,0⟩,-1⟩,⟨1,⟨0,1,1,0⟩,1⟩,⟨2,⟨1,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,-1⟩,1⟩]
  | (4,9) => [⟨0,⟨0,0,0,0⟩,-1⟩,⟨1,⟨0,0,1,0⟩,1⟩,⟨2,⟨1,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (4,10) => [⟨0,⟨-1,0,0,0⟩,-1⟩,⟨1,⟨0,1,1,0⟩,1⟩,⟨2,⟨0,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨-1,0,0,0⟩,1⟩]
  | (4,11) => [⟨1,⟨0,0,1,0⟩,-1⟩,⟨1,⟨0,1,1,0⟩,-1⟩,⟨2,⟨0,0,1,0⟩,-1⟩,⟨2,⟨1,0,1,0⟩,-1⟩,⟨3,⟨0,0,1,0⟩,2⟩]
  | (5,2) => [⟨0,⟨0,0,0,0⟩,1⟩,⟨1,⟨0,0,0,-1⟩,1⟩,⟨2,⟨1,0,1,0⟩,-1⟩,⟨3,⟨0,0,1,0⟩,1⟩,⟨4,⟨0,0,0,-1⟩,-1⟩]
  | (5,8) => [⟨0,⟨0,0,0,0⟩,1⟩,⟨1,⟨0,0,1,0⟩,-1⟩,⟨2,⟨1,0,1,0⟩,-1⟩,⟨3,⟨0,0,1,0⟩,1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (5,10) => [⟨0,⟨0,0,0,0⟩,1⟩,⟨1,⟨0,0,1,0⟩,1⟩,⟨2,⟨1,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (6,1) => [⟨0,⟨0,1,0,0⟩,-1⟩,⟨1,⟨0,1,1,0⟩,-1⟩,⟨2,⟨0,0,0,-1⟩,1⟩,⟨3,⟨0,0,1,0⟩,1⟩,⟨4,⟨0,1,0,0⟩,1⟩]
  | (6,9) => [⟨0,⟨0,1,0,0⟩,1⟩,⟨1,⟨0,1,1,0⟩,1⟩,⟨2,⟨0,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,1,0,0⟩,-1⟩]
  | (8,1) => [⟨1,⟨0,0,0,0⟩,2⟩,⟨3,⟨0,-1,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,-1⟩,⟨4,⟨0,0,-1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (8,2) => [⟨0,⟨-1,0,-1,0⟩,-1⟩,⟨0,⟨0,1,0,1⟩,-1⟩,⟨2,⟨0,0,0,0⟩,2⟩,⟨3,⟨-1,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,-1⟩]
  | (8,3) => [⟨0,⟨0,1,0,1⟩,1⟩,⟨1,⟨0,0,0,0⟩,-1⟩,⟨2,⟨0,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,0,-1,0⟩,1⟩]
  | (8,4) => [⟨4,⟨-1,0,0,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (8,5) => [⟨0,⟨0,0,0,1⟩,1⟩,⟨1,⟨0,0,0,0⟩,-1⟩,⟨2,⟨0,-1,0,0⟩,-1⟩,⟨3,⟨0,-1,0,0⟩,1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (8,6) => [⟨0,⟨0,1,0,1⟩,1⟩,⟨1,⟨-1,0,0,0⟩,-1⟩,⟨2,⟨0,0,0,0⟩,-1⟩,⟨3,⟨-1,0,0,0⟩,1⟩,⟨4,⟨-1,0,0,0⟩,1⟩]
  | (8,7) => [⟨0,⟨0,0,0,1⟩,-1⟩,⟨0,⟨0,1,0,1⟩,-1⟩]
  | (9,2) => [⟨0,⟨0,0,-1,0⟩,1⟩,⟨1,⟨0,0,0,0⟩,1⟩,⟨2,⟨1,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,0,-1,0⟩,-1⟩]
  | (9,4) => [⟨0,⟨0,0,0,1⟩,-1⟩,⟨1,⟨0,0,0,0⟩,1⟩,⟨2,⟨0,-1,0,0⟩,1⟩,⟨3,⟨0,-1,0,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (9,6) => [⟨0,⟨0,0,0,1⟩,1⟩,⟨1,⟨0,0,0,0⟩,1⟩,⟨2,⟨1,0,0,0⟩,1⟩,⟨3,⟨0,0,0,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (10,1) => [⟨0,⟨0,1,0,1⟩,-1⟩,⟨1,⟨0,1,0,0⟩,-1⟩,⟨2,⟨0,0,0,0⟩,1⟩,⟨3,⟨0,0,0,0⟩,1⟩,⟨4,⟨0,1,0,0⟩,1⟩]
  | (10,4) => [⟨0,⟨0,1,0,1⟩,-1⟩,⟨1,⟨-1,0,0,0⟩,1⟩,⟨2,⟨0,0,0,0⟩,1⟩,⟨3,⟨-1,0,0,0⟩,-1⟩,⟨4,⟨0,1,0,0⟩,1⟩]
  | (10,5) => [⟨0,⟨0,1,0,1⟩,1⟩,⟨1,⟨0,1,0,0⟩,1⟩,⟨2,⟨0,0,0,0⟩,1⟩,⟨3,⟨0,0,0,0⟩,-1⟩,⟨4,⟨0,1,0,0⟩,-1⟩]
  | (11,4) => [⟨1,⟨0,0,0,0⟩,-1⟩,⟨1,⟨0,1,0,0⟩,-1⟩,⟨2,⟨0,0,0,0⟩,-1⟩,⟨2,⟨1,0,0,0⟩,-1⟩,⟨3,⟨0,0,0,0⟩,2⟩]
  | (12,1) => [⟨0,⟨0,0,0,1⟩,-1⟩,⟨1,⟨0,0,1,0⟩,-1⟩,⟨2,⟨0,-1,0,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,1⟩,⟨4,⟨0,0,0,0⟩,1⟩]
  | (12,2) => [⟨0,⟨-1,0,0,0⟩,1⟩,⟨1,⟨-1,0,0,0⟩,1⟩,⟨2,⟨0,0,1,0⟩,-1⟩,⟨3,⟨0,0,1,0⟩,1⟩,⟨4,⟨-1,0,0,0⟩,-1⟩]
  | (12,3) => [⟨0,⟨0,0,0,1⟩,1⟩,⟨1,⟨0,0,1,0⟩,1⟩,⟨2,⟨0,0,1,0⟩,1⟩,⟨3,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,-1⟩]
  | (13,2) => [⟨0,⟨0,0,0,0⟩,-1⟩,⟨0,⟨0,0,0,1⟩,-1⟩,⟨1,⟨0,0,0,0⟩,-1⟩,⟨1,⟨0,0,1,0⟩,-1⟩,⟨4,⟨0,0,0,0⟩,2⟩]
  | (14,1) => [⟨2,⟨0,0,0,0⟩,-1⟩,⟨2,⟨0,0,1,0⟩,-1⟩]
  | _ => []


/-- All complete native vertex stars and their actual face rows are
constructed rather than postulated. -/
theorem native_flag_count : nativeFlags.length = 120 := by decide +kernel

def baryCheck (f : Flag) : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
    decide (dotI (baryI f.order i)
      (psub (pointChartI f.vs[j]!) (pointChartI f.vs[0]!)) =
        ((if i=j then 1 else 0) - (if i=0 then 1 else 0) : Int))

theorem actual_barycentric_duality :
    nativeFlags.all baryCheck = true := by decide +kernel

def wedgeRegular (r : Nat × Nat) (f : Flag) : Bool :=
  let (i,j) := extraPairI r.1 r.2 f
  let w := wedgeDataI r.1 r.2 f
  decide ((otherVertices r.1 r.2 f).length=2 ∧
    0<det4I (pointChartI (maskPoint r.1)) (pointChartI (maskPoint (r.1+r.2)))
      (pointChartI f.vs[i]!) (pointChartI f.vs[j]!) ∧
    0<w.A1 ∧ 0<w.A2 ∧ w.den≠0 ∧
    0<hingeGramI r.1 r.2 ∧ w.A1*w.A2<w.K^2 ∧
    1024*w.den^2 = 81*hingeGramI r.1 r.2*(w.K^2-w.A1*w.A2))

theorem actual_wedge_regular :
    actualRows.all (fun r => (faceFlags r.1 r.2).all (wedgeRegular r))=true := by
  decide +kernel

/-- Exact complete kernel-certified reconstruction from actual 120
native flags, barycentric edge differentials, physical conormals, oriented
hinge star and signed normalized wedge derivative formula. -/
theorem actual_complete_stencil :
    actualRows.all (fun r => decide (reconstructedRow r = expectedRow r))=true := by
  decide +kernel

noncomputable section

def termEval (a b c d : ℂ) (x : Nat → ℂ) (t : Term) : ℂ :=
  (t.coeff : ℂ) * a^t.phase.a * b^t.phase.b * c^t.phase.c *
    d^t.phase.d * x t.mode

def termsEval (a b c d : ℂ) (x : Nat → ℂ) : List Term → ℂ
  | [] => 0
  | t::ts => termEval a b c d x t + termsEval a b c d x ts

theorem insert_preserves_eval (a b c d : ℂ) (x : Nat→ℂ)
    (t : Term) (ts : List Term) :
    termsEval a b c d x (insertTerm t ts) =
      termEval a b c d x t + termsEval a b c d x ts := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    by_cases h : t.mode=u.mode ∧ t.phase=u.phase
    · simp [insertTerm,samePhase,h,termsEval,termEval,h.1,h.2]
      ring
    · by_cases hk : key t < key u
      · simp [insertTerm,samePhase,h,hk,termsEval]
      · simp [insertTerm,samePhase,h,hk,termsEval,ih]
        ring

theorem normalized_preserves_eval (a b c d : ℂ) (x : Nat→ℂ) (ts : List Term) :
    termsEval a b c d x (normalized ts)=termsEval a b c d x ts := by
  have hf (us : List Term) :
      termsEval a b c d x (us.filter (fun t => t.coeff != 0)) =
        termsEval a b c d x us := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      by_cases hu : u.coeff=0
      · simp [hu,termsEval,termEval,ih]
      · simp [hu,termsEval,ih]
  unfold normalized
  rw [hf]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [List.foldr,insert_preserves_eval,ih,termsEval]

def rodVal (x0 x1 x2 x3 x4 : ℂ) : Nat → ℂ
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => x4

/-- Every archived row evaluates exactly to the previously verified
complex native stencil, including actual negative character powers. -/
theorem expected_evaluates (r : Nat × Nat) (h : r ∈ actualRows)
    (a b c d x0 x1 x2 x3 x4 : ℂ) :
    termsEval a b c d (rodVal x0 x1 x2 x3 x4) (expectedRow r) =
      D a b c d x0 x1 x2 x3 x4 r := by
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst r
  all_goals simp [expectedRow,termsEval,termEval,rodVal,D,zpow_neg_one] <;> ring

/-- On each true unpinned hinge, the sum of all native wedge/edge
differentials with actual Bloch character factors IS D, not a
separately fitted or hypothesized stencil. -/
theorem reconstruction_evaluates (r : Nat × Nat) (h : r∈actualRows)
    (a b c d x0 x1 x2 x3 x4 : ℂ) :
    termsEval a b c d (rodVal x0 x1 x2 x3 x4)
      ((faceFlags r.1 r.2).flatMap (wedgeTerms r.1 r.2)) =
        D a b c d x0 x1 x2 x3 x4 r := by
  have heq : reconstructedRow r = expectedRow r := by
    have hraw := (List.all_eq_true.mp actual_complete_stencil) r h
    exact of_decide_eq_true hraw
  rw [← normalized_preserves_eval a b c d (rodVal x0 x1 x2 x3 x4),
    ← show reconstructedRow r = normalized ((faceFlags r.1 r.2).flatMap (wedgeTerms r.1 r.2)) from rfl,
    heq]
  exact expected_evaluates r h a b c d x0 x1 x2 x3 x4

#print axioms actual_barycentric_duality
#print axioms actual_wedge_regular
#print axioms actual_complete_stencil
#print axioms reconstruction_evaluates
end
end LQG.Continuum.EPRLNativeWedgeDerivative
