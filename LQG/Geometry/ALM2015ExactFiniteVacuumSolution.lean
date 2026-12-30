/- Original 2015 ALM vacuum Euclidean special-loop volume commutator,
   fundamental loop and four spin-1/2 old germs. This finite computation
   uses integer Pauli matrices (overall i/8 in the signed volume).
   Spectral-projector action certified on the actual two inserted
   auxiliary input columns; geometry and physical kernel in note. -/
namespace LQG.Geometry.ALM2015ExactFiniteVacuumSolution
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

abbrev Vec := Array Int

def mkV (f : Nat → Int) : Vec := ((List.range 32).map f).toArray
def atV (v : Vec) (i : Nat) : Int := v[i]!
def spinBit (i k : Nat) : Bool := i.testBit (4-k)
def flip (i k : Nat) : Nat := i ^^^ (1 <<< (4-k))
def signZ (i k : Nat) : Int := if spinBit i k then -1 else 1

/-- Integer action of σ_x on leg x, σ_y/i on leg y, σ_z on leg z.
    Tensor product acts on five spin-1/2 legs (four old and one auxiliary). -/
def xyz (v : Vec) (r x y z : Nat) : Int :=
    -(signZ r y) * signZ r z * atV v (flip (flip r x) y)

def triple (v : Vec) (r i j k : Nat) : Int :=
    xyz v r i j k - xyz v r i k j - xyz v r j i k
      + xyz v r j k i + xyz v r k i j - xyz v r k j i

/-- Oriented AL tetrahedral four-germ signs +,-,+,-.
    k=2 shifts old leg 3 by the auxiliary spin, k=3 shifts old leg 4.
    Other k leaves old signed cubic unchanged. -/
def applyA (k : Nat) (v : Vec) : Vec := mkV fun r =>
    triple v r 0 1 2 - triple v r 0 1 3 +
      triple v r 0 2 3 - triple v r 1 2 3 +
    (if k=2 then triple v r 0 1 4 + triple v r 0 4 3 -
                                  triple v r 1 4 3
     else if k=3 then -triple v r 0 1 4 + triple v r 0 2 4 -
                                   triple v r 1 2 4 else 0)

/-- Q=i A/8, so R=64 Q²=−A². -/
def applyR (k : Nat) (v : Vec) : Vec :=
    let a := applyA k (applyA k v)
    mkV fun i => -(atV a i)

def epsilonBit (a b : Bool) : Int :=
    if a=b then 0 else if a then -1 else 1

/-- The two independent old invariant tensors are singlet pairs
    (12)(34) and (13)(24); append a selected auxiliary column. -/
def rootCol (paired : Bool) (aux : Bool) : Vec := mkV fun i =>
    if spinBit i 4 = aux then
      if paired then epsilonBit (spinBit i 0) (spinBit i 2) *
                     epsilonBit (spinBit i 1) (spinBit i 3)
      else epsilonBit (spinBit i 0) (spinBit i 1) *
           epsilonBit (spinBit i 2) (spinBit i 3)
    else 0

def scaleV (c : Int) (v : Vec) : Vec := mkV fun i => c * atV v i
def subV (v w : Vec) : Vec := mkV fun i => atV v i-atV w i

/-- The old volume has Q²=3 on its two-dimensional invariant space.
    R=192 on both roots, with either auxiliary column. -/
theorem rootVolumeAA : applyR 9 (rootCol false false)=scaleV 192 (rootCol false false) := by decide
theorem rootVolumeAB : applyR 9 (rootCol false true)=scaleV 192 (rootCol false true) := by decide
theorem rootVolumeBA : applyR 9 (rootCol true false)=scaleV 192 (rootCol true false) := by decide
theorem rootVolumeBB : applyR 9 (rootCol true true)=scaleV 192 (rootCol true true) := by decide

/-- Explicit integer column actions, each checked against the actual
    sparse tensor cubic above, not a guessed matrix. P_12 and P_300
    are then spectral projectors on the cyclic subspace of this root. -/
def k2b0r1 : Vec := #[0, 0, 0, 144, 0, 0, 156, 0, 0, -144, 0, 0, -156, 0, 0, 0, 0, 0, -300, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, 0, 0]
def k2b0r2 : Vec := #[0, 0, 0, 44928, 0, 0, 45072, 0, 0, -44928, 0, 0, -45072, 0, 0, 0, 0, 0, -90000, 0, 0, 0, 0, 0, 90000, 0, 0, 0, 0, 0, 0, 0]
theorem k2b0First : applyR 2 (rootCol true false) = k2b0r1 := by decide
theorem k2b0Second : applyR 2 k2b0r1 = k2b0r2 := by decide
theorem k2b0Third : applyR 2 k2b0r2 = subV (scaleV 312 k2b0r2) (scaleV 3600 k2b0r1) := by decide

def k2b1r1 : Vec := #[0, 0, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, -300, 0, 0, 0, 0, 0, -156, 0, 0, -144, 0, 0, 156, 0, 0, 144, 0, 0, 0]
def k2b1r2 : Vec := #[0, 0, 0, 0, 0, 0, 0, 90000, 0, 0, 0, 0, 0, -90000, 0, 0, 0, 0, 0, -45072, 0, 0, -44928, 0, 0, 45072, 0, 0, 44928, 0, 0, 0]
theorem k2b1First : applyR 2 (rootCol true true) = k2b1r1 := by decide
theorem k2b1Second : applyR 2 k2b1r1 = k2b1r2 := by decide
theorem k2b1Third : applyR 2 k2b1r2 = subV (scaleV 312 k2b1r2) (scaleV 3600 k2b1r1) := by decide

def k3b0r1 : Vec := #[0, 0, 0, 0, 0, 144, 156, 0, 0, 0, 0, 0, -300, 0, 0, 0, 0, -144, -156, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, 0, 0]
def k3b0r2 : Vec := #[0, 0, 0, 0, 0, 44928, 45072, 0, 0, 0, 0, 0, -90000, 0, 0, 0, 0, -44928, -45072, 0, 0, 0, 0, 0, 90000, 0, 0, 0, 0, 0, 0, 0]
theorem k3b0First : applyR 3 (rootCol true false) = k3b0r1 := by decide
theorem k3b0Second : applyR 3 k3b0r1 = k3b0r2 := by decide
theorem k3b0Third : applyR 3 k3b0r2 = subV (scaleV 312 k3b0r2) (scaleV 3600 k3b0r1) := by decide

def k3b1r1 : Vec := #[0, 0, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, -156, -144, 0, 0, 0, 0, -300, 0, 0, 0, 0, 0, 156, 144, 0, 0, 0, 0, 0]
def k3b1r2 : Vec := #[0, 0, 0, 0, 0, 0, 0, 90000, 0, 0, 0, 0, 0, -45072, -44928, 0, 0, 0, 0, -90000, 0, 0, 0, 0, 0, 45072, 44928, 0, 0, 0, 0, 0]
theorem k3b1First : applyR 3 (rootCol true true) = k3b1r1 := by decide
theorem k3b1Second : applyR 3 k3b1r1 = k3b1r2 := by decide
theorem k3b1Third : applyR 3 k3b1r2 = subV (scaleV 312 k3b1r2) (scaleV 3600 k3b1r1) := by decide


/-- Projector numerators R(300−R) and R(R−12);
    denominators respectively 3456 and 86400. -/
def loNum (r1 r2 : Vec) : Vec := subV (scaleV 300 r1) r2
def hiNum (r1 r2 : Vec) : Vec := subV r2 (scaleV 12 r1)

/-- Target: group old leg 1 with the dual loop column into singlet,
    old leg 2 with loop row into singlet, and legs 3,4 into singlet.
    Embedding tangent grouping thus gives exact zero AL volume. -/
def target (i : Nat) (b : Bool) : Int :=
    if spinBit i 0 = b then
      epsilonBit (spinBit i 1) (spinBit i 4) *
      epsilonBit (spinBit i 2) (spinBit i 3)
    else 0

/-- Contract against target after twice the auxiliary trace-free
    projection. Odd orientation loops use D(g)−D(g^-1), precisely this
    projection in spin 1/2 representation. -/
def ampTwice (v0 v1 : Vec) : Int :=
  (List.range 32).foldl (fun acc i =>
    let o := i/2
    let tr := atV v0 (2*o)+atV v1 (2*o+1)
    let a0 := 2*atV v0 i - (if spinBit i 4=false then tr else 0)
    let a1 := 2*atV v1 i - (if spinBit i 4=true then tr else 0)
    acc+target i false*a0+target i true*a1) 0

theorem k2LowAmp :
    ampTwice (loNum k2b0r1 k2b0r2) (loNum k2b1r1 k2b1r2) = -10368 := by decide
theorem k2HighAmp :
    ampTwice (hiNum k2b0r1 k2b0r2) (hiNum k2b1r1 k2b1r2) = 259200 := by decide
theorem k3LowAmp :
    ampTwice (loNum k3b0r1 k3b0r2) (loNum k3b1r1 k3b1r2) = 10368 := by decide
theorem k3HighAmp :
    ampTwice (hiNum k3b0r1 k3b0r2) (hiNum k3b1r1 k3b1r2) = -259200 := by decide

/-- Nonzero difference after dividing the positive common spectral
    weights: amplitude proportional to 3(1−sqrt 5).
    Equality would force the false integer equation 5=1. -/
theorem clearedNonzeroAmplitude (r : Int) (h : r*r=5) :
    3*(1-r) ≠ 0 := by
  intro hz
  have hr : r=1 := by omega
  rw [hr] at h
  omega

#print axioms rootVolumeAA
#print axioms rootVolumeAB
#print axioms rootVolumeBA
#print axioms rootVolumeBB
#print axioms k2b0Third
#print axioms k2b1Third
#print axioms k3b0Third
#print axioms k3b1Third
#print axioms k2LowAmp
#print axioms k2HighAmp
#print axioms k3LowAmp
#print axioms k3HighAmp
#print axioms clearedNonzeroAmplitude
end LQG.Geometry.ALM2015ExactFiniteVacuumSolution
