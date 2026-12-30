import Std.Tactic

/-! Fixed-face-area original-QSD metric slopes glue if their values on
the three opposite-edge colours survive the triangle identifications.
Exact closed S³ examples below: the 4-simplex boundary forbids them;
its barycentric subdivision admits a measurable Regge scalar slope. -/
namespace LQG.Kinematics.KS.QSDGlobalCurvaturePulse
open Lean.Grind
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

section
variable {R : Type} [CommRing R]

/-- Differentials of the four equilateral triangle areas give unsigned
triangle-edge sums. Opposite edges must have equal slopes over ℝ. -/
theorem tetrahedron_four_faces (a b c d e f : R)
    (h0 : a+b+d=0) (h1 : a+c+e=0) (h2 : b+c+f=0)
    (h3 : d+e+f=0) :
    2*(a-f)=0 ∧ 2*(b-e)=0 ∧ 2*(c-d)=0 ∧ 2*(a+b+c)=0 := by grind

/-- Exact uniform inverse row of the ten triangle-area differentials
on the unsubdivided boundary of the 4-simplex. Coefficients depend
only on how many endpoints of the target edge 01 belong to each face. -/
theorem boundary_inverse (a b c d e f g h i k : R) :
    6*a =
      2*((a+b+e)+(a+c+f)+(a+d+g))
      -((b+c+h)+(b+d+i)+(c+d+k)+(e+f+h)+(e+g+i)+(f+g+k))
      +2*(h+i+k) := by grind

/-- A transposition of the three classes leaves one shape direction.
A 3-cycle leaves none in characteristic zero. -/
theorem holonomy_stabilizers (x y z : R) (ht : x+y+z=0) :
    (x=y → z= -(2*x)) ∧ (x=y → y=z → 3*x=0) := by grind

/-- Equilateral edge squared lengths U,V,W of a disphenoid are allowed
to move, but all four congruent triangle areas are a single Heron law.
The tangent plane of that law is x+y+z=0. -/
theorem heron_first_jet (u x y z t : R) :
    2*((u+t*x)*(u+t*y)+(u+t*y)*(u+t*z)+(u+t*z)*(u+t*x))
      -((u+t*x)^2+(u+t*y)^2+(u+t*z)^2) =
    3*u^2+2*u*t*(x+y+z)+t^2*(2*(x*y+y*z+z*x)-x^2-y^2-z^2) := by grind

/-- Scaled first derivative of twice the length times deficit. p
represents pi; theta is the unperturbed angle, v the common multiple
in dtheta=v*x. x is the Gram slope, 8*d(length/length0)=x. -/
theorem scalar_first_jet (p theta v D x : R) :
    2*((2*p-D*theta)*x+8*(-D*v*x)) =
      4*p*x-2*D*x*(theta+8*v) := by grind

/-- All tetrahedra contribute two incidences to each opposite class.
This is the equilateral Schlaefli cancellation, not a cancellation of
the unweighted global edge slopes. -/
theorem incidence_cancels (t x y z v : R) (h : x+y+z=0) :
    2*t*x+2*t*y+2*t*z=0 ∧
    v*(2*t*x+2*t*y+2*t*z)=0 := by grind

/-- For a closed tetrahedral mesh, putting (0,y,-y) on opposite
colour classes of its barycentric subdivision leaves a global edge
surplus of 2 f₃ y independently of the number f₂ of old triangles. -/
theorem arbitrary_barycentric_surplus (f2 f3 y : R) :
    (3*f2+6*f3)*y+(4*f3+3*f2)*(-y)=2*f3*y := by grind

theorem sphere_normalized_scalar (x y p : R) :
    p*(40*x+60*y+50*(-x-y))=10*p*(y-x) := by grind

/-- Symmetrized product rule in the concentrated-symbol limit only
requires first currents and uses both wings, not commutation of length
and local dihedral angle. -/
theorem symmetric_product_response (l e dl de : R) :
    dl*e+l*de+de*l+e*dl=2*(e*dl+l*de) := by grind
end

/-- Nonempty proper faces of a labelled four-simplex as bitsets. -/
def faces : List Nat := (List.range 30).map (·+1)
def card (a : Nat) : Nat := ((List.range 5).filter (fun k => a.testBit k)).length
def nested (a b : Nat) : Bool := a != b && (a &&& b) == a
def rankEdges (p q : Nat) : Nat := ((faces.filter (fun a => card a==p+1)).map
    (fun a => (faces.filter (fun b => card b==q+1 && nested a b)).length)).sum

def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1)*factorial n
/-- A flag containing an inclusion A_p < B_q is an ordering in the
three successive disjoint pieces A, B\A, [5]\B. -/
def degree (p q : Nat) := factorial (p+1)*factorial (q-p)*factorial (4-q)

def rankPairs : List (Nat × Nat) := [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

theorem exact_sphere_face_edge_count :
    rankPairs.map (fun e => rankEdges e.1 e.2)=[20,20,30,30,20,30] := by decide +kernel

theorem exact_sphere_hinge_degrees :
    rankPairs.map (fun e => degree e.1 e.2)=[6,6,4,4,6,4] := by decide +kernel

theorem exact_sphere_edge_tetra_incidence :
    rankPairs.map (fun e => rankEdges e.1 e.2 * degree e.1 e.2)=
       [120,120,120,120,120,120] := by decide +kernel

theorem exact_sphere_totals :
    factorial 5=120 ∧ (rankPairs.map (fun e => rankEdges e.1 e.2)).sum=150 := by decide +kernel

end LQG.Kinematics.KS.QSDGlobalCurvaturePulse
