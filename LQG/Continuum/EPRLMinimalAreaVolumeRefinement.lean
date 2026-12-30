import LQG.Continuum.EPRLStackedShapeIsometry

/-! Native 1-to-4 stellar refinement at fixed ordinary area and volume.
The finite support classification uses parity of twice-spin, not a spin cutoff.
The centroid identity is coordinatewise and hence holds in Euclidean R^3. -/
namespace LQG.Continuum.EPRLMinimalAreaVolumeRefinement

def links : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def oddLinks (m : Nat) : List (Nat × Nat) :=
  (links.zipIdx.filter fun z => m.testBit z.2).map Prod.fst
def degree (m v : Nat) : Nat :=
  ((oddLinks m).filter fun e => e.1 == v || e.2 == v).length
def vertices : List Nat := List.range 4
def types (m : Nat) := vertices.map (degree m)
def oddGauss (m : Nat) : Bool := (types m).all fun d => d % 2 == 1
def classes := (List.range 64).filter oddGauss
def numFour (m : Nat) := ((types m).filter fun d => d == 3).length

/-- All unbounded spin labels induce one of these eight parity supports. -/
theorem fourExteriorHalfSupports :
    classes.length=8 ∧
    (classes.filter (fun m => (oddLinks m).length==2 && numFour m==0)).length=3 ∧
    (classes.filter (fun m => (oddLinks m).length==3 && numFour m==1)).length=4 ∧
    (classes.filter (fun m => (oddLinks m).length==6 && numFour m==4)).length=1 := by
  decide +kernel

/-- A nonzero integer-labelled edge costs strictly more than a half edge.
With >=2 odd edges, <=3 half-area units then force no such edge at all. -/
theorem noExtraIntegerAtMinimalArea (o u : Nat) (ho : 2≤o) (h : o+u≤3)
    (hs : 0<u → o+u<3) : u=0 := by omega

def pairParity (m : Nat) : Bool := ((types m).zip ([1,1,0,0] : List Nat)).all
  (fun z => z.1 % 2 == z.2)
theorem bivalentParentMinimum :
    ((List.range 64).filter fun m => pairParity m && (oddLinks m).length == 1)=[1] ∧
    types 1=[1,1,0,0] ∧ types 0=[0,0,0,0] := by decide +kernel

/-- One active tetra creates three bivalents; every old bivalent creates two. -/
def bivalentCount : Nat → Nat | 0 => 0 | n+1 => 2*bivalentCount n+3
theorem bivalentCountExact (r : Nat) : bivalentCount r+3=3*2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [bivalentCount,Nat.pow_succ]
    omega

/-- Squared sum of all six Euclidean edges, coordinatewise. -/
def edge2 (a b c d : Rat) :=
  (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2
def childSum (a b c d : Rat) :=
  let m := (a+b+c+d)/4
  edge2 m b c d + edge2 a m c d + edge2 a b m d + edge2 a b c m
theorem barycentricRandomContraction (a b c d : Rat) :
    4*childSum a b c d=11*edge2 a b c d := by
  dsimp [childSum,edge2]
  grind

theorem occupiedRegionVariance (p v : Rat) :
    p*(v-p*v)^2+(1-p)*(p*v)^2=v^2*p*(1-p) := by grind
theorem jointCovariance (a v : Rat) :
    a*v/4-(a/2)*(v/4)=a*v/8 ∧ 0-(a/2)*(v/4)= -(a*v/8) := by
  constructor <;> grind

end LQG.Continuum.EPRLMinimalAreaVolumeRefinement
