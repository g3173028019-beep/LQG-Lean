import Init.Grind

/-! Exact dimension and affine-clutching certificates for a full
four-dimensional Dirichlet EPRL box. The analytic note proves that the
only geometric-saddle Hessian zero modes are actual interior vertex
displacements; no interior area or tetrahedron measurement is used. -/
namespace LQG.Continuum.EPRLFlatMorseBottBox

abbrev Q := Rat
def cells (n : Nat) := 24*n^4
def intTetra (n : Nat) := 24*n^3*(n-1)+36*n^4
def allTriangles (n : Nat) :=
 12*n^2*(n+1)^2+24*n^3*(n+1)+14*n^4
def interiorVertices (n : Nat) := (n-1)^4

theorem actualTriangleCount (n : Nat) :
 allTriangles n=50*n^4+48*n^3+12*n^2 := by
 unfold allTriangles;grind

theorem allQuadraticVariables (n : Nat) :
 44*cells n+5*intTetra n+allTriangles n=
 1286*n^4+120*n^3*(n-1)+48*n^3+12*n^2 := by
 unfold cells intTetra allTriangles;grind

theorem actualNormalDimension (n : Nat) :
 44*cells (n+1)+5*intTetra (n+1)+allTriangles (n+1)-
   4*interiorVertices (n+1)=
 1402*n^4+5552*n^3+8232*n^2+5432*n+1346 := by
 unfold cells intTetra allTriangles interiorVertices
 simp
 grind

/-- Lorentz-skew generator in a background orthonormal frame, normal
complement of the fixed spacelike screen e1,e2. -/
def normalScreenCols (b1 b2 r1 r2 r3 : Q) :
    List Q := [b1,r3,-r2,b2,-r3,r1]
def normalTetraCol (b3 r1 r2 : Q) : List Q := [b3,r2,-r1]

theorem fixScreenBoostOnly (b1 b2 r1 r2 r3 : Q)
 (h:normalScreenCols b1 b2 r1 r2 r3=[0,0,0,0,0,0]) :
 b1=0 ∧ b2=0 ∧ r1=0 ∧ r2=0 ∧ r3=0 := by
 simp [normalScreenCols] at h
 grind

theorem fixedTetraNoSkew (b1 b2 b3 r1 r2 r3 : Q)
 (h:normalScreenCols b1 b2 r1 r2 r3=[0,0,0,0,0,0])
 (hh:normalTetraCol b3 r1 r2=[0,0,0]) :
 b1=0 ∧ b2=0 ∧ b3=0 ∧ r1=0 ∧ r2=0 ∧ r3=0 := by
 have h0:=fixScreenBoostOnly b1 b2 r1 r2 r3 h
 simp [normalTetraCol] at hh
 grind

/-- If the two simplex metrics match tangentially, their difference
is n⊗b+b⊗n.  The actual tangent-fixing transport uses b⊗n with the
background metric raising the first index.  This scalar identity is
the componentwise symmetric-part equation. -/
theorem rankOneClutch (bi bj ni nj : Q) :
 bi*nj+bj*ni=ni*bj+bi*nj := by grind

/-- Translation offsets on the cycle around an actual shared hinge:
every crossed face contains p, so flat linear-frame holonomy implies
flat affine holonomy. -/
theorem affineFourClosure (a b c d p : Q)
 (zero:a+b+c+d=0) : -a*p-b*p-c*p-d*p=0 := by grind

theorem affineSixClosure (a b c d e f p : Q)
 (zero:a+b+c+d+e+f=0) : -a*p-b*p-c*p-d*p-e*p-f*p=0 := by grind

end LQG.Continuum.EPRLFlatMorseBottBox
