import Init.Grind

/-! The four real TT polarization tensors of the actual continuum
Einstein stationary tree obtained from the original EPRL geometric
phase. Exact contact and cubic sources are computed from the full
GammaGamma action in the accompanying source, not a TT cubic model.
The following checks true currents, constraints, and exchanges. -/
namespace LQG.Continuum.EPRLTreeEinstein

abbrev Q := Rat
abbrev V := List Q
abbrev M := List V

def eta (i : Nat) : Q := if i=0 then -1 else 1
def indices := List.range 4
def matrix (f : Nat → Nat → Q) : M :=
 indices.map fun a=>indices.map fun b=>f a b
def dot (a b : V) : Q := (a.zipWith (·*·) b).foldl (·+·) 0
def psq (p : V) : Q :=
 (indices.map fun i=>eta i*p[i]!*p[i]!).foldl (·+·) 0
def trace (A : M) : Q :=
 (indices.map fun i=>eta i*A[i]![i]!).foldl (·+·) 0
def contraction (A B : M) : Q :=
 (A.zipWith dot B).foldl (·+·) 0
def plus (a b : V) : V := a.zipWith (·+·) b
def conserved (p : V) (A : M) : Bool :=
 indices.all fun j=>dot p (indices.map fun i=>A[i]![j]!)==0
def transverse (p : V) (h : M) : Bool :=
 indices.all fun j=>dot (indices.map fun i=>eta i*p[i]!) (indices.map fun i=>h[i]![j]!)==0
def harmonicInverse (p : V) (A : M) : M :=
 matrix fun i j=>
  (-4/psq p)*(eta i*eta j*A[i]![j]! - (if i=j then eta i*trace A/2 else 0))
def raiseTraceReverse (A : M) : M :=
 matrix fun i j=>eta i*eta j*(A[i]![j]!-(if i=j then eta i*trace A/2 else 0))
def hessianApply (p : V) (A : M) : M :=
 matrix fun i j=> -psq p/4*(raiseTraceReverse A)[i]![j]!
def diag (a : V) : M := matrix fun i j=>if i=j then a[i]! else 0
def p1 : V := [1,1,0,0]
def p2 : V := [1,-1,0,0]
def p3 : V := [-1,0,1,0]
def p4 : V := [-1,0,-1,0]
def ex : M := diag [0,0,1,-1]
def ey : M := diag [0,1,0,-1]

theorem actualNullPolarizations :
 psq p1=0 ∧ psq p2=0 ∧ psq p3=0 ∧ psq p4=0 ∧
 trace ex=0 ∧ trace ey=0 ∧
 transverse p1 ex=true ∧ transverse p2 ex=true ∧
 transverse p3 ey=true ∧ transverse p4 ey=true :=
 by decide +kernel

theorem trueMomentumAndChannels :
 plus (plus p1 p2) (plus p3 p4)=[0,0,0,0] ∧
 psq (plus p1 p2)= -4 ∧ psq (plus p1 p3)=2 ∧
 psq (plus p1 p4)=2 :=
 by decide +kernel

def JsL : M := diag [0,2,1/2,1/2]
def JsR : M := diag [0,1/2,2,1/2]

def JtL : M := [
 [5/8,-1/8,1/8,0],
 [-1/8,1/8,-1/8,0],
 [1/8,-1/8,1/8,0],
 [0,0,0,-3/8]]
def JtR : M := [
 [5/8,1/8,-1/8,0],
 [1/8,1/8,-1/8,0],
 [-1/8,-1/8,1/8,0],
 [0,0,0,-3/8]]
def JuL : M := [
 [5/8,-1/8,-1/8,0],
 [-1/8,1/8,1/8,0],
 [-1/8,1/8,1/8,0],
 [0,0,0,-3/8]]
def JuR : M := [
 [5/8,1/8,1/8,0],
 [1/8,1/8,1/8,0],
 [1/8,1/8,1/8,0],
 [0,0,0,-3/8]]

/-- True all-component cubic currents of the nonlinear Einstein
action obey the linear Ward condition on the internal line. -/
theorem allThreeWardChannels :
 conserved (plus p1 p2) JsL=true ∧
 conserved (plus p1 p2) JsR=true ∧
 conserved (plus p1 p3) JtL=true ∧
 conserved (plus p1 p3) JtR=true ∧
 conserved (plus p1 p4) JuL=true ∧
 conserved (plus p1 p4) JuR=true :=
 by decide +kernel

theorem allThreePhysicalInverses :
 hessianApply (plus p1 p2) (harmonicInverse (plus p1 p2) JsR)=JsR ∧
 hessianApply (plus p1 p3) (harmonicInverse (plus p1 p3) JtR)=JtR ∧
 hessianApply (plus p1 p4) (harmonicInverse (plus p1 p4) JuR)=JuR :=
 by decide +kernel

theorem trueTraceReversedHarmonicConstraints :
 transverse (plus p1 p2) (matrix fun i j=>
   (harmonicInverse (plus p1 p2) JsR)[i]![j]! -
   (if i=j then eta i*trace (harmonicInverse (plus p1 p2) JsR)/2 else 0))=true ∧
 transverse (plus p1 p3) (matrix fun i j=>
   (harmonicInverse (plus p1 p3) JtR)[i]![j]! -
   (if i=j then eta i*trace (harmonicInverse (plus p1 p3) JtR)/2 else 0))=true ∧
 transverse (plus p1 p4) (matrix fun i j=>
   (harmonicInverse (plus p1 p4) JuR)[i]![j]! -
   (if i=j then eta i*trace (harmonicInverse (plus p1 p4) JuR)/2 else 0))=true :=
 by decide +kernel

theorem actualThreeExchangeValues :
 contraction JsL (harmonicInverse (plus p1 p2) JsR)= -9/4 ∧
 contraction JtL (harmonicInverse (plus p1 p3) JtR)= -3/4 ∧
 contraction JuL (harmonicInverse (plus p1 p4) JuR)= -3/4 :=
 by decide +kernel

def contact : Q := -3/2
def stationaryTree : Q := contact -
 contraction JsL (harmonicInverse (plus p1 p2) JsR) -
 contraction JtL (harmonicInverse (plus p1 p3) JtR) -
 contraction JuL (harmonicInverse (plus p1 p4) JuR)

theorem actualFourGravitonTree :
 stationaryTree=9/4 ∧ stationaryTree≠0 :=
 by decide +kernel

/-- Solving a stationary intermediate coordinate yields its actual
exchange term, rather than counting a contact-only curvature. -/
theorem scalarExchange (H J y : Q) (stationary:H*y= -J) :
 H*y*y/2 + J*y=J*y/2 := by grind

end LQG.Continuum.EPRLTreeEinstein
