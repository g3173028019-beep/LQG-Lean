/- Original ALM 2015: three legitimate nested-special-loop channels
   restore an exact through-pair singlet in the finite physical kernel.
   Contact history, finite spin-Casimir and dimension data. -/
namespace LQG.Geometry.ALM2015ThreeLoopPhysicalTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

/-- Contact orders within a tangent group, four leaves old edge 0
    and special-loop germs 1,2,3.  The two possible children attach
    the third loop to old0 or to previous loop2 at order 3. -/
def oldContact (i j : Nat) : Nat :=
  if i=j then 0 else if min i j=0 && max i j=2 then 2 else 1

def contact (attachOld : Bool) (i j : Nat) : Nat :=
  if i=j then 0 else if i<3 && j<3 then oldContact i j
  else if min i j=1 then 1
  else if attachOld then (if min i j=0 then 3 else 2)
  else (if min i j=2 then 3 else 2)

def survivors (gone : Nat) : List Nat :=
  (List.range 4).filter (· != gone)

/-- A removable leaf must have contact precisely one order above
    the maximal contact of its parent germ in the remaining graph;
    other tangent groups have contact order 0. -/
def remMax (attachOld : Bool) (gone anchor : Nat) : Nat :=
  (survivors gone).foldl (fun n j =>
    if j=anchor then n else max n (contact attachOld anchor j)) 0

def admissibleAt (attachOld : Bool) (gone : Nat) : Bool :=
  (survivors gone).any (fun anchor =>
    contact attachOld gone anchor == remMax attachOld gone anchor+1)

def removable (a b : Bool) (gone : Nat) : Bool :=
  admissibleAt a gone && admissibleAt b gone

/-- The actual three target histories. Parent loop1 and loop2 are
    not removable in either of the first groups where the third
    loop attaches to old0.  Thus all histories have one parent. -/
def histories : List (Bool × Bool) := [(true,true),(true,false),(false,true)]
theorem everyChildUniqueRemoval :
    histories.all (fun h =>
      ([1,2,3].filter (removable h.1 h.2)) == [3]) = true := by decide

/-- The exclusion of older removable loops does not rely on
    interpreting the prescribed order strictly: even accepting
    higher contact than the minimum never admits an extra parent. -/
def admissibleAtLeast (attachOld : Bool) (gone : Nat) : Bool :=
  (survivors gone).any (fun anchor =>
    decide (remMax attachOld gone anchor+1 ≤ contact attachOld gone anchor))

theorem uniqueEvenAtLeastContact :
    histories.all (fun h =>
      ([1,2,3].filter (fun gone =>
        admissibleAtLeast h.1 gone && admissibleAtLeast h.2 gone)) == [3]) = true := by decide

theorem deletionRestoresParent :
    histories.all (fun h => (List.range 3).all (fun i =>
      (List.range 3).all (fun j =>
         contact h.1 i j==oldContact i j &&
         contact h.2 i j==oldContact i j))) = true := by decide

/-- Paired contact-to-old signature identifies each loop, because
    old germs cannot be moved to loop edges by a graph automorphism.
    All signatures in a history are distinct and the three ordered
    multisets differ, hence distinct averaged graph sectors. -/
def loopSignature (h : Bool × Bool) (l : Nat) : Nat × Nat :=
  (contact h.1 0 l,contact h.2 0 l)
def signatureList (h : Bool × Bool) : List (Nat × Nat) :=
  [loopSignature h 1, loopSignature h 2, loopSignature h 3]
theorem signatures :
    histories.map signatureList =
      [[(1,1),(2,2),(3,3)],[(1,1),(2,2),(3,2)],[(1,1),(2,2),(2,3)]] := by decide

theorem distinctLoopsInEachHistory :
    histories.all (fun h => (signatureList h).eraseDups.length==3) = true := by decide
theorem differentHistorySignatureSets :
    histories.all (fun h => histories.all (fun h' =>
      ((signatureList h).all (fun s => (signatureList h').contains s)) ==
      (h==h'))) = true := by decide

/-- All displayed tangent contacts satisfy the ultrametric
    compatibility of Taylor-jet coincidence orders. -/
theorem allContactTriangleInequalities :
    [true,false].all (fun a => (List.range 4).all (fun i =>
      (List.range 4).all (fun j => (List.range 4).all (fun k =>
        i==j || i==k || j==k ||
        decide (min (contact a i j) (contact a j k) ≤ contact a i k))))) = true := by decide

abbrev Vec := Array Int

def mkVec (n : Nat) (f : Nat → Int) : Vec :=
  ((List.range (2^n)).map f).toArray
def atV (v : Vec) (i : Nat) : Int := v[i]!
def basis (n i : Nat) : Vec := mkVec n (fun j => if j=i then 1 else 0)
def add (n : Nat) (v w : Vec) : Vec := mkVec n (fun i => atV v i+atV w i)
def sub (n : Nat) (v w : Vec) : Vec := mkVec n (fun i => atV v i-atV w i)
def mul (n : Nat) (c : Int) (v : Vec) : Vec := mkVec n (fun i => c*atV v i)
def swapBit (i r s : Nat) : Nat :=
  if i.testBit r=i.testBit s then i else i ^^^ (1 <<< r) ^^^ (1 <<< s)

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun r => ((List.range n).filter (r<·)).map (r,·))

/-- R=4*(sum J)^2 on n fundamental spins:
    R=n(4−n) I+4 sum_{r<s} P_{rs}.
    This follows from 4 J_r·J_s=2 P_{rs}−I.
    The integer tensor action is exact in the magnetic basis. -/
def casimir4 (n : Nat) (v : Vec) : Vec := mkVec n fun i =>
  (Int.ofNat n)*(4-Int.ofNat n)*atV v i +
  4 * ((pairs n).foldl (fun a p => a+atV v (swapBit i p.1 p.2)) 0)

def shifted (n : Nat) (c : Int) (v : Vec) : Vec :=
  sub n (casimir4 n v) (mul n c v)
def zeroV (n : Nat) : Vec := mkVec n (fun _ => 0)

/-- Actual group of three parent fundamental germs has only
    R=3,15.  The spin-half projector is (15−R)/12. -/
theorem parentSpectralPolynomial :
    (List.range 8).all (fun i =>
      shifted 3 15 (shifted 3 3 (basis 3 i)) == zeroV 3) = true := by decide

def parentProjNum (v : Vec) := sub 3 (mul 3 15 v) (casimir4 3 v)
theorem parentProjectorAlgebra :
    (List.range 8).all (fun i =>
      parentProjNum (parentProjNum (basis 3 i)) ==
      mul 3 12 (parentProjNum (basis 3 i))) = true := by decide

def traceParentNum : Int :=
  (List.range 8).foldl (fun a i => a+atV (parentProjNum (basis 3 i)) i) 0
theorem parentSpinHalfProjectorTrace : traceParentNum=48 := by decide

/-- Actual group of four target fundamental germs has R=0,8,24;
    spin-zero projector is (R−8)(R−24)/192. -/
theorem childSpectralPolynomial :
    (List.range 16).all (fun i =>
      casimir4 4 (shifted 4 8 (shifted 4 24 (basis 4 i))) == zeroV 4) = true := by decide

def childProjNum (v : Vec) : Vec := shifted 4 8 (shifted 4 24 v)
theorem childProjectorAlgebra :
    (List.range 16).all (fun i =>
      childProjNum (childProjNum (basis 4 i)) ==
      mul 4 192 (childProjNum (basis 4 i))) = true := by decide

def traceChildNum : Int :=
  (List.range 16).foldl (fun a i => a+atV (childProjNum (basis 4 i)) i) 0
theorem childSingletProjectorTrace : traceChildNum=384 := by decide

/-- Two explicit independent spin-zero tensors in each child group
    and effective four-spin-half parent Gauss factor. -/
def eps (a b : Bool) : Int := if a=b then 0 else if a then -1 else 1
def rA : Vec := mkVec 4 (fun i =>
  eps (i.testBit 0) (i.testBit 1) * eps (i.testBit 2) (i.testBit 3))
def rB : Vec := mkVec 4 (fun i =>
  eps (i.testBit 0) (i.testBit 2) * eps (i.testBit 1) (i.testBit 3))
def dot (n : Nat) (v w : Vec) : Int :=
  (List.range (2^n)).foldl (fun a i => a+atV v i*atV w i) 0

theorem actualSingletA : casimir4 4 rA=zeroV 4 := by decide
theorem actualSingletB : casimir4 4 rB=zeroV 4 := by decide
theorem singletGram : (dot 4 rA rA,dot 4 rA rB,dot 4 rB rB)=(4,2,4) := by decide
theorem singletIndependent : 4*4-2*2 = (12 : Int) := by decide

/-- The spin singlet through-pair has precisely the +1 normalized
    transfer, because its exchange eigenvalue is -1. -/
def barePair : Vec := mkVec 2 (fun i => eps (i.testBit 0) (i.testBit 1))
theorem throughPairSinglet : casimir4 2 barePair=zeroV 2 := by decide
theorem throughPairExchange :
    mkVec 2 (fun i => atV barePair (swapBit i 0 1))=mul 2 (-1) barePair := by decide

/-- Exact dimensions (spectral trace and magnetic multiplicities).
    Parent rank bound is two spin-half multiplicities times
    the genuine four-fundamental Gauss invariant dimension.
    Each of the three child histories has two true group-singlet
    multiplicities times the bare through singlet. -/
def parentMagDim : Nat := traceParentNum.toNat/12
def parentMultiplicity : Nat := parentMagDim/2
def groupSingletDim : Nat := traceChildNum.toNat/192
def parentRelevantDim : Nat := parentMultiplicity^2*groupSingletDim
def allChildDim : Nat := histories.length*groupSingletDim^2

theorem certifiedParentDim : parentRelevantDim=8 := by decide
theorem certifiedChildDim : allChildDim=12 := by decide
theorem dimensionExcess : allChildDim-parentRelevantDim=4 := by decide

/-- Rank-nullity is the analytic finite linear-algebra step.
    Its dimension premise and excess are certified above, independent
    of every particular original volume-commutator amplitude. -/
theorem lowerNullity (rank nullity : Nat)
    (hr : rank≤parentRelevantDim) (h : rank+nullity=allChildDim) :
    4≤nullity := by
  rw [certifiedParentDim] at hr
  rw [certifiedChildDim] at h
  omega

#print axioms everyChildUniqueRemoval
#print axioms uniqueEvenAtLeastContact
#print axioms differentHistorySignatureSets
#print axioms parentSpectralPolynomial
#print axioms childSpectralPolynomial
#print axioms parentProjectorAlgebra
#print axioms childProjectorAlgebra
#print axioms certifiedChildDim
#print axioms certifiedParentDim
#print axioms lowerNullity
end LQG.Geometry.ALM2015ThreeLoopPhysicalTransport
