/- Original ALM 2015 finite graph-changing vacuum kernel:
   exact spin-half tensor evidence for a physical refinement obstruction.
   The original constraint and continuum statements are analytic in note. -/
namespace LQG.Geometry.ALM2015PhysicalRefinementWilson
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Pair := Nat × Nat
def allPairs : List Pair := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def complement (p : Pair) : Pair :=
  if p = (0,1) then (2,3) else if p = (0,2) then (1,3)
  else if p = (0,3) then (1,2) else if p = (1,2) then (0,3)
  else if p = (1,3) then (0,2) else (0,1)

def bit (k x : Nat) : Bool := x.testBit k
def eps (x y : Bool) : Int := if x=y then 0 else if x then -1 else 1

/-- All six actual one-loop target tensors after identifying the dual
    fundamental with the ordinary fundamental by epsilon.  First two
    factors pair each tangent old germ with its loop endpoint, and the
    remaining two old germs pair with each other. -/
def target (p : Pair) (i : Nat) : Int :=
  let q := complement p
  eps (bit p.1 i) (bit 4 i) * eps (bit p.2 i) (bit 5 i) *
      eps (bit q.1 i) (bit q.2 i)

def exchange (p : Pair) (i : Nat) : Nat :=
  if bit p.1 i=bit p.2 i then i
  else i ^^^ (1 <<< p.1) ^^^ (1 <<< p.2)

def targetNorm (w : Pair) : Int :=
  (List.range 64).foldl (fun acc i => acc + target w i * target w i) 0
def overlap (w p : Pair) : Int :=
  (List.range 64).foldl
    (fun acc i => acc + target w i * target w (exchange p i)) 0

/-- The target has three singlets each squared norm 2. -/
theorem everyTargetNorm :
    allPairs.all (fun w => targetNorm w == 8) = true := by decide

/-- The pair singlet projection is (I−exchange)/2.  Hence the
    corresponding squared norm is (8−overlap)/2.  It is 8 only
    for the unused pair of old legs, and 2 in every other channel.
    This is a full 6×6 statement about the actual loop tensors. -/
theorem everyPairProjection :
    allPairs.all (fun w => allPairs.all (fun p =>
      (targetNorm w - overlap w p) ==
      (if p = complement w then 16 else 4))) = true := by decide

/-- Exact swap action on the 64-dimensional intertwiner tensor space. -/
theorem allExchangesInvolutive :
    allPairs.all (fun p => (List.range 64).all (fun i =>
      exchange p (exchange p i) == i)) = true := by decide

/-- The root invariant tensor perpendicular to pair-(0,1) singlet is
    2 r_B−r_A, and lies in both complementary triplets. -/
def rootA (i : Nat) : Int :=
  eps (bit 0 i) (bit 1 i) * eps (bit 2 i) (bit 3 i)
def rootB (i : Nat) : Int :=
  eps (bit 0 i) (bit 2 i) * eps (bit 1 i) (bit 3 i)
def triplet (i : Nat) : Int := 2*rootB i-rootA i
def dot16 (v w : Nat → Int) : Int :=
  (List.range 16).foldl (fun a i => a+v i*w i) 0

theorem rootSingletTripletOrthogonal : dot16 rootA triplet = 0 := by decide
theorem tripletNorm : dot16 triplet triplet = 12 := by decide
theorem tripletExchange12 :
    (List.range 16).all (fun i =>
      triplet (exchange (0,1) i) == triplet i) = true := by decide
theorem tripletExchange34 :
    (List.range 16).all (fun i =>
      triplet (exchange (2,3) i) == triplet i) = true := by decide

/-- For spin half, 4 J_a·J_b = 2 exchange_{ab}−I.
    Each cross pair in the actual triplet-triplet singlet has
    normalized expectation −2/4; each direct triplet has +1/4. -/
def fluxNumerator (p : Pair) : Int :=
    2*dot16 triplet (fun i => triplet (exchange p i))-dot16 triplet triplet

theorem allRootPairFluxes :
    allPairs.all (fun p => fluxNumerator p ==
      (if p=(0,1) || p=(2,3) then 12 else -24)) = true := by decide

/-- On the six-germ target, all old pairs except the complementary
    bare pair have normalized expectation zero; that bare pair is a
    singlet.  This certifies the actual local observable values before
    taking the original physical kernel projection. -/
theorem allTargetPairFluxes :
    allPairs.all (fun w => allPairs.all (fun p =>
      2*overlap w p - targetNorm w ==
       (if p=complement w then -24 else 0))) = true := by decide

/-- Fine graph: replace old physical link 0--2 by a connected
    eight-active-vertex gadget.  Every edge is nontrivial and every
    vertex has four different ordinary neighbors. -/
def adj : Array (List Nat) :=
  #[[4,5,8,10],[2,3,6,9],[1,3,9,13],[1,2,7,8],[0,6,7,8],
    [0,6,8,9],[1,4,5,7],[3,4,6,9],[0,3,4,5],[1,2,5,7],
    [0,14,15,16],[12,13,15,17],[11,15,16,17],[2,11,16,17],
    [10,15,16,17],[10,11,12,14],[10,12,13,14],[11,12,13,14]]
def nbr (i : Nat) : List Nat := adj[i]!
def valid : Bool := (List.range 18).all fun i =>
  (nbr i).length==4 && !(nbr i).contains i &&
  (nbr i).all (fun j => j<18 && (nbr j).contains i)
theorem fourRegularFine : valid=true := by decide

def triangles (i : Nat) : Nat :=
  (nbr i).foldl (fun a j =>
    a+((nbr i).filter (fun k => j<k && (nbr j).contains k)).length) 0
def colors : Array Nat := ((List.range 18).map triangles).toArray
def sig (c : Array Nat) (i : Nat) : Nat × Nat :=
  (c[i]!, (nbr i).foldl (fun a j => a+5^c[j]!) 0)
def ltSig (x y : Nat × Nat) : Bool :=
  x.1<y.1 || (x.1==y.1 && x.2<y.2)
def refine (c : Array Nat) : Array Nat :=
  ((List.range 18).map fun i =>
    ((List.range 18).filter (fun j => ltSig (sig c j) (sig c i))).length).toArray
def refinedColors : Array Nat := refine (refine colors)
theorem fineRigid : refinedColors.toList.Nodup := by decide

def pathEdges (l : List Nat) : Bool :=
  (l.zip l.tail).all (fun p => (nbr p.1).contains p.2)

/-- A genuine inserted path between the former two endpoints;
    the other side of the old Wilson cycle remains untouched. -/
theorem newPath : pathEdges [0,10,16,13,2]=true := by decide
theorem unchangedReturnPath : pathEdges [2,9,5,0]=true := by decide
theorem oldLinkActuallyRemoved : (nbr 0).contains 2=false := by decide
theorem allCycleVerticesDistinct : [0,10,16,13,2,9,5].Nodup := by decide

/-- Local transfer eigenvalues times three are 3 or -1:
    any product has absolute value <=3^n, with equality only if
    every component is the exact singlet. This is an exact finite
    algebraic consequence; strict operator contraction on a true
    physical kernel uses the singlet-exclusion proof in the note. -/
def transfer (s : Bool) : Nat := if s then 3 else 1
def magProduct : List Bool → Nat
| [] => 1
| s :: ss => transfer s * magProduct ss

theorem magLe (ss : List Bool) : magProduct ss ≤ 3^ss.length := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
      cases s <;> simp [magProduct, transfer, Nat.pow_succ] <;> omega

theorem strictIfTriplet (ss : List Bool) (h : ss.contains false=true) :
    magProduct ss < 3^ss.length := by
  induction ss with
  | nil => simp at h
  | cons s ss ih =>
      cases s with
      | false =>
          have hh := magLe ss
          have hp : 0 < 3^ss.length := Nat.pow_pos (by decide)
          simp [magProduct, transfer, Nat.pow_succ]
          omega
      | true =>
          simp at h
          have hmem : ss.contains false=true := by simpa using h
          have hh := ih hmem
          simp [magProduct, transfer, Nat.pow_succ]
          omega

#print axioms everyPairProjection
#print axioms allRootPairFluxes
#print axioms allTargetPairFluxes
#print axioms fineRigid
#print axioms strictIfTriplet
end LQG.Geometry.ALM2015PhysicalRefinementWilson
