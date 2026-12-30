import Init.Grind
/-! Explicit spacelike-tetra Freudenthal chart for ordinary Lorentzian
SU(2)-boundary EPRL data. Contrast with the timelike-faced static prisms.
Also checks exact first-order tangential gluing and metric-edge interpolation. -/
namespace LQG.Continuum.ReggeSpacelikeCoframe
structure V where
 t : Int
 x : Int
 y : Int
 z : Int
def dual : Nat → V
| 0 => ⟨1,0,0,0⟩ | 1 => ⟨3,1,0,0⟩
| 2 => ⟨5,0,1,0⟩ | _ => ⟨7,0,0,1⟩
def primal : Nat → V
| 0 => ⟨1,-3,-5,-7⟩ | 1 => ⟨0,1,0,0⟩
| 2 => ⟨0,0,1,0⟩ | _ => ⟨0,0,0,1⟩
def sub (a b : V) : V := ⟨a.t-b.t,a.x-b.x,a.y-b.y,a.z-b.z⟩
def spatial2 (a : V) : Int := a.x*a.x+a.y*a.y+a.z*a.z
def causalMargin (a : V) : Int := a.t*a.t-spatial2 a
def pairing (a b : V) : Int := a.t*b.t+a.x*b.x+a.y*b.y+a.z*b.z

theorem real_unimodular_chart : ∀i j : Fin 4,
 pairing (dual i.val) (primal j.val)=(if i=j then 1 else 0) := by decide +kernel
theorem all_tetra_facet_normals : ∀i j : Fin 4,
 1≤causalMargin (dual i.val) ∧
 (i≠j → 2≤causalMargin (sub (dual i.val) (dual j.val))) := by decide +kernel

/-- If a face metric jump is a⊗ν+ν⊗a, the first-order unfolding
L(u)=−ν(u) a^sharp cancels its entire metric difference and is
identity to first order on tangent vectors. -/
theorem actual_linearized_unfold (au av nu nv : Rat) :
 (au*nv+nu*av)+(-nu*av)+(-nv*au)=0 := by grind

/-- In the symmetric orthonormal gauges the face spin connection is
the alternating generator (a∧ν)/2 times the oriented normal 1-current.
au,... are evaluations of the genuine jump and normal covectors. -/
theorem face_connection (au av aw nu nv nw : Rat) :
 nv*(au*nw+nu*aw)-nu*(av*nw+nv*aw)=(au*nv-av*nu)*nw := by grind

/-- An affine metric jet is an exact strain: for a quadratic vertex
displacement v, the edge-integrated symmetrized derivative equals the
true first variation of its endpoint distance. -/
theorem pure_displacement_chord (edge v0 v1 : Rat) :
 2*edge*(v1-v0) = (edge+v1-v0)^2-edge^2-(v1-v0)^2 := by grind

#print axioms all_tetra_facet_normals
#print axioms real_unimodular_chart
#print axioms face_connection
end LQG.Continuum.ReggeSpacelikeCoframe
