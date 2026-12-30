import Init.Grind
/-! Exact reconstruction certificate on an ordinary spacelike-tetra
Lorentzian 4-simplex: the Gram of edge vectors is the inverse of the
Gram of the four calibrated barycentric conormals. No Euclidean
substitution or assumption of a positive 4-Gram. -/
namespace LQG.Continuum.ReggeEPRLIntrinsicTomography
structure V where
 t : Int
 x : Int
 y : Int
 z : Int

def plus (a b : V) : V := ⟨a.t+b.t,a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : V) : V := ⟨a.t-b.t,a.x-b.x,a.y-b.y,a.z-b.z⟩
def mink (a b : V) : Int := -a.t*b.t+a.x*b.x+a.y*b.y+a.z*b.z
def ev (a b : V) : Int := a.t*b.t+a.x*b.x+a.y*b.y+a.z*b.z

def edge (i : Fin 4) : V := match i.val with
 | 0 => ⟨1,-3,-5,-7⟩ | 1 => ⟨1,-2,-5,-7⟩
 | 2 => ⟨1,-2,-4,-7⟩ | _ => ⟨1,-2,-4,-6⟩
def conormal (i : Fin 4) : V := match i.val with
 | 0 => ⟨-2,-1,0,0⟩ | 1 => ⟨-2,1,-1,0⟩
 | 2 => ⟨-2,0,1,-1⟩ | _ => ⟨7,0,0,1⟩
def S (i j : Fin 4) := mink (edge i) (edge j)
def B (i j : Fin 4) := mink (conormal i) (conormal j)
def rawProduct (i j : Fin 4) := S i 0*B 0 j+S i 1*B 1 j+S i 2*B 2 j+S i 3*B 3 j

theorem dual_basis : ∀ i j : Fin 4, ev (conormal i) (edge j) = if i=j then 1 else 0 := by decide +kernel
theorem inverse_edge_gram : ∀ i j : Fin 4, rawProduct i j = if i=j then 1 else 0 := by decide +kernel
theorem future_normal_closure :
 let t:=plus (plus (conormal 0) (conormal 1)) (plus (conormal 2) (conormal 3));
 t.t=1 ∧ t.x=0 ∧ t.y=0 ∧ t.z=0 := by decide +kernel
theorem spacelike_facets_and_edges : ∀ i : Fin 4, B i i<0 ∧ 0<S i i := by decide +kernel

/-- Four times the spatial triangle's area determinant in terms of
squared side lengths, scaled once more by 4 to avoid division. -/
theorem triangle_rescales (scale a b d : Rat) :
 4*(scale*a)*(scale*b) - (scale*a+scale*b-scale*d)^2 =
 scale^2*(4*a*b-(a+b-d)^2) := by grind
#print axioms inverse_edge_gram
#print axioms dual_basis
#print axioms triangle_rescales
end LQG.Continuum.ReggeEPRLIntrinsicTomography
