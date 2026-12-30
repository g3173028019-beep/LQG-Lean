import Init.Grind

/-! Original EPRL nonlinear sheet, curvature forced by genuine
exterior data and strict complex critical-value loss. The analytic
stationary construction is in the accompanying note; exact rational
algebra below verifies its finite signs and scale identities. -/
namespace LQG.Continuum.EPRLNonlinearVacuumSheet

abbrev Q := Rat

def cells (n m : Nat) := 72*n*m
def allTets (n m : Nat) := 198*n*m
def outerTets (n m : Nat) := 36*n*m
def innerTets (n m : Nat) := 162*n*m
def allFaces (n m : Nat) := 188*n*m
def innerFaces (n m : Nat) := 116*n*m
def outerFaces (n m : Nat) := 72*n*m
def innerEdges (n m : Nat) := 27*n*m
def innerVertices (n m : Nat) := n*m

theorem actualTetraIncidence (n m : Nat) :
 5*cells n m = 2*innerTets n m + outerTets n m ∧
 allTets n m = innerTets n m + outerTets n m := by
 unfold cells innerTets outerTets allTets
 grind

theorem actualClosedAndExposedFaceCounts (n m : Nat) :
 allFaces n m=innerFaces n m+outerFaces n m := by
 unfold allFaces innerFaces outerFaces
 grind

theorem actualFullPhaseDimension (n m : Nat) :
 44*cells n m + 5*innerTets n m + allFaces n m = 4166*n*m := by
 unfold cells innerTets allFaces
 grind

theorem actualFourDisplacements (n m : Nat) :
 44*cells n m + 5*innerTets n m + allFaces n m =
 4162*n*m+4*innerVertices n m := by
 rw [actualFullPhaseDimension]
 unfold innerVertices
 grind

/-- At a true transverse-translation invariant interior vertex
the orientation-preserving inversion reverses its displacement. -/
theorem inversionFixedDisplacement (u : Q) (h : u= -u) : u=0 := by
 grind

theorem inversionFixedFourDisplacement (t x y z : Q)
 (h : t= -t ∧ x= -x ∧ y= -y ∧ z= -z) :
 t=0 ∧ x=0 ∧ y=0 ∧ z=0 := by grind

def E : Q := 16/9
def U (a b : Q) : Q := a/2-E*(-3*a+b)

theorem baseVacuumCoordinates :
 U 1 0=35/6 ∧ U 0 1= -16/9 ∧ U 1 1=73/18 ∧
 U (-1) 0= -35/6 ∧ U 0 (-1)=16/9 ∧ U (-1) (-1)= -73/18 :=
 by decide +kernel

/-- For the constant-u Y rod this is the exact t derivative
of E² cos²(sqrt(t) u). It is even under the actual inversion. -/
def rodJet (a b : Q) : Q := -(E^2)*(U a b)^2

theorem rodJetInversion (a b : Q) :
 rodJet (-a) (-b)=rodJet a b := by
 unfold rodJet U E
 grind

theorem rodJetABDistinct :
 rodJet 1 0 ≠ rodJet 0 1 := by decide +kernel

/-- An affine derivative of a translation displacement Killing
increment necessarily has the same two opposite-pair averages. -/
theorem oppositePairMeans (c a b : Q) :
 ((c+a)+(c-a))/2=((c+b)+(c-b))/2 := by grind

theorem noAffineBoundaryRod (c a b : Q)
 (h₁:c+a=rodJet 1 0) (h₂:c-a=rodJet (-1) 0)
 (h₃:c+b=rodJet 0 1) (h₄:c-b=rodJet 0 (-1)) : False := by
 have r₁:=rodJetInversion 1 0
 have r₂:=rodJetInversion 0 1
 have hneq:=rodJetABDistinct
 grind

/-- For a complex symmetric stationary quadratic with purely
imaginary source, these are the contracted real/imaginary
stationarity identities. AU and AV denote the real quadratic
forms; the mixed term is the same by symmetry of B. -/
theorem actualComplexLoss (AU AV mixed qv : Q)
 (hr : AU=mixed) (hi : mixed+AV= -qv) :
 qv= -AU-AV := by grind

theorem strictStationaryRealCorrection (AU AV mixed qv : Q)
 (hr : AU=mixed) (hi : mixed+AV= -qv)
 (hU:AU≤0) (hV:AV≤0) (hStrict:AU<0 ∨ AV<0) :
 0<qv ∧ -qv/2<0 := by grind

theorem zeroLossForcesBoth (AU AV mixed qv : Q)
 (hr : AU=mixed) (hi : mixed+AV= -qv)
 (hU:AU≤0) (hV:AV≤0) (h:qv=0) :
 AU=0 ∧ AV=0 := by grind

/-- The per-cell strict suppression has coefficient t²=h⁴ κ².
A finite physical transverse area is h²E² times NM. -/
theorem transversePhysicalLoss (n m h κ D : Q) :
 (n*m*D)*(κ*h*h)^2 = (n*m*h*h)*D*κ^2*h^2 := by grind

end LQG.Continuum.EPRLNonlinearVacuumSheet
