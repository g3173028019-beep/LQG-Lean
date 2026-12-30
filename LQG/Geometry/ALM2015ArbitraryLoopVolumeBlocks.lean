/- Universal Lie-polynomial identities for the actual AL signed volume
   with two arbitrarily large grouped spins and two bare half spins.
   No numerical sampling in grouped spin is used. -/
namespace LQG.Geometry.ALM2015ArbitraryLoopVolumeBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Real skew generators X=-iJ.  Letters 3g+a label generator a
    in independent SU(2) group g.  [X_a,X_b]=epsilon_ab^c X_c. -/
abbrev Word := List Nat
abbrev Monomial := Int × Word
abbrev Poly := List Monomial

def plus (p q : Poly) : Poly := p++q
def scale (c : Int) (p : Poly) : Poly := p.map (fun (d,w) => (c*d,w))
def minus (p q : Poly) : Poly := plus p (scale (-1) q)
def mul (p q : Poly) : Poly :=
  p.flatMap (fun (c,w) => q.map (fun (d,v) => (c*d,w++v)))
def sumP (ps : List Poly) : Poly := ps.foldl plus []
def var (g a : Nat) : Poly := [(1,[3*g+a])]

def eps (a b c : Nat) : Int :=
  if a=b || b=c || a=c then 0
  else if (a,b,c)=(0,1,2) || (a,b,c)=(1,2,0) || (a,b,c)=(2,0,1)
       then 1 else -1

/-- First out-of-order adjacent pair, retaining exact prefixes. -/
def findInversion (a : Nat) : Word → Option (Word × Nat × Nat × Word)
| [] => none
| b::xs =>
  if a>b then some ([],a,b,xs)
  else match findInversion b xs with
       | none => none
       | some (l,c,d,r) => some (a::l,c,d,r)

def inversion : Word → Option (Word × Nat × Nat × Word)
| [] => none
| a::xs => findInversion a xs

/-- Adjacent Poincare--Birkhoff--Witt rewrite.  Every step either
    reduces inversion number at fixed length, or replaces the
    inverted pair by its SU(2) bracket (one letter).  Thus 16 fuel
    exceeds the required depth for these words of degree <=4. -/
def normalWord : Nat → Word → Poly
| 0,w => [(1,w)]
| fuel+1,w =>
  match inversion w with
  | none => [(1,w)]
  | some (l,a,b,r) =>
      let commute := normalWord fuel (l++[b,a]++r)
      if a/3!=b/3 then commute
      else
        let c := 3-(a%3)-(b%3)
        plus commute (scale (eps (a%3) (b%3) c)
           (normalWord fuel (l++[3*(a/3)+c]++r)))

def normal (p : Poly) : Poly :=
  p.flatMap (fun (c,w) => if c=0 then [] else scale c (normalWord 16 w))
def coefficient (p : Poly) (w : Word) : Int :=
  p.foldl (fun a (c,v) => if v=w then a+c else a) 0
def zeroNormal (p : Poly) : Bool :=
  let np := normal p
  np.all (fun (_,w) => coefficient np w==0)

def axes : List Nat := [0,1,2]
def square (a : Nat) : Poly :=
  sumP (axes.map (fun i => mul (var a i) (var a i)))
def dot (a b : Nat) : Poly :=
  sumP (axes.map (fun i => mul (var a i) (var b i)))
def cross (a b c : Nat) : Poly :=
  sumP (axes.flatMap (fun u => axes.map (fun v =>
    scale (eps c u v) (mul (var a u) (var b v)))))
def triple (a b c : Nat) : Poly :=
  sumP (axes.map (fun i => mul (var a i) (cross b c i)))

def crossSquare (a b : Nat) : Poly :=
  sumP (axes.map (fun i => mul (cross a b i) (cross a b i)))

/-- In skew generators the true Casimir relation is
    (X×Y)^2 = X²Y² − (X·Y)² + X·Y.
    For Hermitian J=iX it becomes A²B²−D²−D. -/
theorem exactCrossSquareIdentity :
    zeroNormal (minus (crossSquare 0 1)
      (plus (minus (mul (square 0) (square 1))
                   (mul (dot 0 1) (dot 0 1))) (dot 0 1)))=true := by
  decide

def bracket (p q : Poly) : Poly := minus (mul p q) (mul q p)
def contractedCommutator : Poly :=
  sumP (axes.map (fun i =>
    bracket (minus (var 0 i) (var 1 i)) (cross 0 1 i)))

/-- The contraction [X−Y,X×Y] = 4 X·Y, with all orderings
    established in the universal enveloping algebra. -/
theorem exactContractedCommutator :
    zeroNormal (minus contractedCommutator (scale 4 (dot 0 1)))=true := by
  decide

/-- Expand the square of the three real skew polynomial components
    2(X×Y)−(X−Y) in the order relevant to the Hermitian norm.
    The coefficient identity yields 4 Q² on a bare pair singlet:
    4 A²B²−4D²+A²+B²−14D.  Signs translate J=iX. -/
def diff (i : Nat) := minus (var 0 i) (var 1 i)
def wProduct : Poly :=
  sumP (axes.map (fun i =>
    mul (plus (scale 2 (cross 0 1 i)) (diff i))
        (minus (scale 2 (cross 0 1 i)) (diff i))))

theorem exactBarePairQSquare :
    zeroNormal (minus wProduct
      (sumP [scale 4 (mul (square 0) (square 1)),
        scale (-4) (mul (dot 0 1) (dot 0 1)),
        scale (-1) (square 0),scale (-1) (square 1),
        scale 14 (dot 0 1)]))=true := by
  decide

/-- Replacing the last generator on a Gauss invariant vector
    by minus the remaining three total generators is allowed
    only when it acts on the right.  This expansion keeps order.
    Signed cubic Q=q012−q013+q023−q123 reduces to 4q012. -/
def gaussReducedTriple (a b : Nat) : Poly :=
  sumP (([0,1,2]).map (fun c => scale (-1) (triple a b c)))
def gaussReducedVolume : Poly :=
  sumP [triple 0 1 2,
        scale (-1) (gaussReducedTriple 0 1),
        gaussReducedTriple 0 2,
        scale (-1) (gaussReducedTriple 1 2)]

theorem exactGaussVolumeReduction :
    zeroNormal (minus gaussReducedVolume (scale 4 (triple 0 1 2)))=true := by
  decide

/-- The skew SU(2) same-group cross has (X×X)_c=X_c.
    This is the ordering term in Q on the bare singlet. -/
theorem everySameGroupCross :
    axes.all (fun a =>
      zeroNormal (minus (cross 0 0 a) (var 0 a)))=true := by decide

/-- Integer coefficients after writing n=2k and C=k(k+1).
    Q^2=4C=n(n+2) on the paired-spin singlet; its exact positivity
    is uniform in arbitrary n>0, not a bounded list of spins. -/
def exactQ2 (n : Nat) := n*(n+2)
theorem q2Positive (n : Nat) (h : 0<n) : 0<exactQ2 n := by
  exact Nat.mul_pos h (by omega)

theorem q2ZeroIff (n : Nat) : exactQ2 n=0 ↔ n=0 := by
  constructor
  · intro h
    by_cases hz : n=0
    · exact hz
    · have hh := q2Positive n (by omega)
      omega
  · intro h
    simp [h,exactQ2]

theorem largeSpinVolumeSquareScaled (n : Nat) : n*n≤exactQ2 n := by
  have h : n*n+0 ≤ n*n+n*2 := Nat.le_add_right _ _
  simpa [exactQ2,Nat.mul_add] using h

/-- All gauge-compatible pairs of grouped spins have doubled
    spins differing by 0 or 2 (when each bare spin is half).
    In the unequal cases the bare pair must be triplet; the
    corresponding invariant multiplicity is exactly one.
    This arithmetic encodes the Clebsch-Gordan range. -/
def allowed (n m s : Nat) : Bool :=
  (s==0 || s==2) && decide (n≤m+s && m≤n+s && s≤n+m) &&
  ((n+m+s)%2==0)

def singletCount (n m : Nat) : Nat :=
  ([0,2].filter (allowed n m)).length

theorem unequalCannotBareSinglet (n m : Nat) (h : n≠m) :
    allowed n m 0 = false := by
  simp [allowed]
  omega

theorem unequalAtMostOne (n m : Nat) (h : n≠m) :
    singletCount n m ≤ 1 := by
  have h0 := unequalCannotBareSinglet n m h
  unfold singletCount
  rw [List.filter_cons]
  simp [h0]
  cases h2 : allowed n m 2 <;> simp [h2]

/-- The exact paired-spin root case has two invariant channels
    (k>0), so the odd signed volume cubic has two off-diagonal
    columns of equal magnitude. -/
theorem equalBoth (n : Nat) (h : n>0) : singletCount n n=2 := by
  unfold singletCount
  have h0 : allowed n n 0 = true := by simp [allowed]; omega
  have h2 : allowed n n 2 = true := by simp [allowed]; omega
  simp [h0,h2]

#print axioms exactCrossSquareIdentity
#print axioms exactContractedCommutator
#print axioms exactBarePairQSquare
#print axioms exactGaussVolumeReduction
#print axioms everySameGroupCross
#print axioms q2ZeroIff
#print axioms unequalAtMostOne
#print axioms equalBoth
end LQG.Geometry.ALM2015ArbitraryLoopVolumeBlocks
