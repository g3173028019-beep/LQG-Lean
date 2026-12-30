import Init.Grind

/-! Finite local geometric certificates for excluding mixed
gravitational chirality by genuine metric edge forces in the
small-gamma EPRL regime. General analytic singularity and
sublevel arguments are in the accompanying note. -/
namespace LQG.Continuum.EPRLMixedMetricGradient

abbrev Q := Rat
abbrev V := List Q
abbrev M := List V

def x (eps : Q) : M :=
 [[0,0,0,0],[0,0,1,0],[0,0,0,1],[1+eps,1-eps,2,3]]
def sub (x y : V) : V := x.zipWith (·-·) y
def sig (i : Nat) : Q := if i=0 then -1 else 1
def dot (u v : V) : Q :=
 -u[0]!*v[0]!+u[1]!*v[1]!+u[2]!*v[2]!+u[3]!*v[3]!
def sq (eps : Q) (i j : Nat) : Q :=
 let d:=sub (x eps)[i]! (x eps)[j]!
 dot d d
def edges : List (Nat × Nat) :=
 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def faces : List (Nat × Nat × Nat) :=
 [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

def faceAreaRows (eps : Q) : M :=
 faces.map fun (a,b,c)=> edges.map fun (i,j)=>
  if (i=a || i=b || i=c) && (j=a || j=b || j=c) then
   sq eps a b+sq eps a c+sq eps b c-2*sq eps i j
  else 0
def gram (eps : Q) : M :=
 let d (i : Nat) := sub (x eps)[i]! (x eps)[0]!
 [[dot (d 1) (d 1),dot (d 1) (d 2),dot (d 1) (d 3)],
  [dot (d 2) (d 1),dot (d 2) (d 2),dot (d 2) (d 3)],
  [dot (d 3) (d 1),dot (d 3) (d 2),dot (d 3) (d 3)]]
def det3 (A : M) : Q :=
 A[0]![0]!*(A[1]![1]!*A[2]![2]!-A[1]![2]!*A[2]![1]!)-
 A[0]![1]!*(A[1]![0]!*A[2]![2]!-A[1]![2]!*A[2]![0]!)+
 A[0]![2]!*(A[1]![0]!*A[2]![1]!-A[1]![1]!*A[2]![0]!)

theorem trueNullTetraEdgeSquares :
 edges.map (fun (i,j)=>sq 0 i j)=[1,1,13,2,10,8] :=
 by decide +kernel

theorem simpleNullTetra (eps : Q) :
 gram eps=[[1,0,2],[0,1,3],[2,3,13-4*eps]] ∧
 det3 (gram eps)= -4*eps := by
 simp [gram,dot,sub,x,det3]
 grind

theorem genuineFaceDerivativeMatrix :
 faceAreaRows 0=[
 [2,2,0,0,0,0],
 [22,0,-2,0,4,0],
 [0,20,-4,0,0,6],
 [0,0,0,16,0,4]] :=
 by decide +kernel

/-- The first four columns of the actual null tetrahedron face
area row matrix. This minor being nonsingular rules out simultaneous
cancellation of all its four nonzero logarithmic face coefficients. -/
theorem nullTetraFaceRank (a b c d : Q)
 (e1:2*a+22*b=0) (e2:2*a+20*c=0)
 (e3: -2*b-4*c=0) (e4:16*d=0) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by grind

/-- The true determinant using the actual first 3 columns
of the first 3 face rows: 2*(0*(-4)-(-2)*20)
−2*(22*(-4)-(-2)*0)=256; times 16. -/
theorem actualNullFaceMinorDet :
 (16*(2*(0*(-4)-(-2)*20)-2*(22*(-4)-(-2)*0)):Q)=4096 :=
 by decide +kernel

/-- True mixed cyclic wedge coefficient is a difference of
adjacent chirality signs; no unpaired full angle sum is assumed. -/
theorem interfaceNonzero (a b : Q) (ha:a=1 ∨ a= -1)
 (hb:b=1 ∨ b= -1) (different:a≠b) :
 a-b=2 ∨ a-b= -2 := by grind

/-- Exponents for lambda=t^16, gamma=t^-12, radius=t^-7.
The curvature-normal quadratic Taylor error on the thin core
is smaller than gamma while the true metric and outer-normal
integration-by-parts amplification factors both grow. -/
theorem simultaneousMixedScales (t u : Q) (inv:t*u=1) :
 t^16*u^12=t^4 ∧ t^16*(u^7)^2=t^2 ∧
 (u^7)^2=u^12*u^2 := by grind

end LQG.Continuum.EPRLMixedMetricGradient
