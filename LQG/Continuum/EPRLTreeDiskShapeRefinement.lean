import LQG.Continuum.EPRLTreeDiskExactRimRefinement
import LQG.Continuum.EPRLTreeDiskPositiveGeometry

/-! Exact four-half-spin intrinsic angular covariance in the
true positive degree-three EPRL center, including its
coarse-grained rim transfer. The two scaled singlet-pair
basis vectors allow a purely rational recoupling certificate. -/
namespace LQG.Continuum.EPRLTreeDiskShapeRefinement
abbrev Q := Rat

def basisA (i:Nat) : Q :=
 if i=5 ∨ i=10 then 1 else if i=6 ∨ i=9 then -1 else 0
def basisB (i:Nat) : Q :=
 if i=3 ∨ i=12 then 2 else
 if i=5 ∨ i=6 ∨ i=9 ∨ i=10 then -1 else 0

def dot (a b:Nat→Q) : Q :=
 (List.range 16).foldl (fun z i=>z+a i*b i) 0

theorem exactScaledGaussGram :
 dot basisA basisA=4 ∧ dot basisB basisB=12 ∧ dot basisA basisB=0 :=
 by decide +kernel

def swapBits (i x y:Nat) : Nat :=
 let a := (i/x)%2
 let b := (i/y)%2
 i-a*x-b*y+a*y+b*x

def swap12 (i:Nat) := swapBits i 8 4
def swap23 (i:Nat) := swapBits i 4 2
def swap13 (i:Nat) := swapBits i 8 2

/-- Exact rational recoupling on the complete two-dimensional
four-spin-half Gauss space, in scaled basis A,B. -/
theorem firstMiddleExchange :
 (List.range 16).all (fun i=>
 basisA (swap12 i)== -basisA i ∧ basisB (swap12 i)==basisB i)=true :=
 by decide +kernel

theorem secondMiddleExchange :
 (List.range 16).all (fun i=>
 basisA (swap23 i)==(basisA i+basisB i)/2 ∧
 basisB (swap23 i)==(3*basisA i-basisB i)/2)=true :=
 by decide +kernel

theorem thirdMiddleExchange :
 (List.range 16).all (fun i=>
 basisA (swap13 i)==(basisA i-basisB i)/2 ∧
 basisB (swap13 i)==(-3*basisA i-basisB i)/2)=true :=
 by decide +kernel

structure M2 where
 a : Q
 b : Q
 c : Q
 d : Q
 deriving DecidableEq

def mul (x y:M2) : M2 :=
 ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
  x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩

def sub (x y:M2) : M2 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def scale (z:Q) (x:M2) : M2 := ⟨z*x.a,z*x.b,z*x.c,z*x.d⟩
def trace (x:M2) : Q := x.a+x.d
def unit : M2 := ⟨1,0,0,1⟩
def s12 : M2 := ⟨-1,0,0,1⟩
def s23 : M2 := ⟨1/2,3/2,1/2,-1/2⟩
def s13 : M2 := ⟨1/2,-3/2,-1/2,-1/2⟩

/-- The original middle-node permutation symmetry makes
the exact integrated transfer scalar on this irreducible
Gauss space; no assumption about its eigenvalues is used. -/
theorem commutingRecouplingScalar (x:M2)
 (h1:mul x s12=mul s12 x) (h2:mul x s23=mul s23 x) :
 x=scale x.a unit := by
 have hb := congrArg M2.b h1
 have hc := congrArg M2.c h1
 have ha := congrArg M2.b h2
 simp [mul,s12,s23] at hb hc ha
 have hb0 : x.b=0 := by grind
 have hc0 : x.c=0 := by grind
 have hd : x.a=x.d := by grind
 cases x
 simp_all [scale,unit]

/-- Centered cosine equals 2/3 times the actual physical
spin-leg exchange. The cut conditional state is I/2. -/
def centeredAngle (s:M2) := scale (2/3) s
def angle (s:M2) := sub (centeredAngle s) (scale (1/3) unit)

def covariance (x y:M2) : Q :=
 (trace (mul x y)+trace (mul y x))/4

theorem physicalMeanAngles :
 trace (angle s12)/2 = -1/3 ∧ trace (angle s23)/2 = -1/3 ∧
 trace (angle s13)/2 = -1/3 := by decide +kernel

theorem exactAngleVariances :
 covariance (centeredAngle s12) (centeredAngle s12)=4/9 ∧
 covariance (centeredAngle s23) (centeredAngle s23)=4/9 ∧
 covariance (centeredAngle s13) (centeredAngle s13)=4/9 :=
 by decide +kernel

theorem physicalDistinctAngleCovariance :
 covariance (centeredAngle s12) (centeredAngle s23) = -2/9 ∧
 covariance (centeredAngle s12) (centeredAngle s13) = -2/9 ∧
 covariance (centeredAngle s23) (centeredAngle s13) = -2/9 :=
 by decide +kernel

def comm (x y:M2) := sub (mul x y) (mul y x)

theorem trueNoncommutingAngleNorm :
 -trace (mul (comm (centeredAngle s12) (centeredAngle s23))
             (comm (centeredAngle s12) (centeredAngle s23)))/2=16/27 :=
 by decide +kernel

end LQG.Continuum.EPRLTreeDiskShapeRefinement
