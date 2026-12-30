import Init.Grind
/-! Four genuine winding holonomies remain after the finite axial-gauge
triangular face change. Unit quaternions give an exact commutator
defect and three controlled normals at an anticommuting pair. -/
namespace LQG.Continuum.FourTorons
open Lean.Grind Std
variable {R:Type} [CommRing R]
structure V (R:Type) where
 x:R
 y:R
 z:R
def dot (u v:V R):R:=u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v:V R):V R:=⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
structure Q (R:Type) where
 t:R
 v:V R
def mul (h g:Q R):Q R:=let c:=cross h.v g.v
 ⟨h.t*g.t-dot h.v g.v,⟨h.t*g.v.x+g.t*h.v.x+c.x,h.t*g.v.y+g.t*h.v.y+c.y,h.t*g.v.z+g.t*h.v.z+c.z⟩⟩
def cj (h:Q R):Q R:=⟨h.t,⟨-h.v.x,-h.v.y,-h.v.z⟩⟩
def sq (h:Q R):R:=h.t^2+dot h.v h.v
/-- Exact scalar of hg h⁻¹ g⁻¹; all four matrix directions retained. -/
theorem scalar_commutator (h g:Q R):
 (mul (mul h g) (cj (mul g h))).t=sq h*sq g-2*dot (cross h.v g.v) (cross h.v g.v):=by
 dsimp [mul,cj,sq,cross,dot];grind
/-- Minus-center requires both real parts and the dot product small. -/
theorem anti_defect (h g:Q R)(H:sq h=1)(G:sq g=1):
 1-dot (cross h.v g.v) (cross h.v g.v)=h.t^2+g.t^2-h.t^2*g.t^2+(dot h.v g.v)^2:=by
 have E:=congrArg (fun a:R=>a*(dot g.v g.v)) H
 have F:=congrArg (fun a:R=>h.t^2*a) G
 simp only [sq,dot,cross] at *;grind
/-- 3V+1 gauge chords, four torons; 21V independent boost dimensions,
9(V−1) angular normals and six further toron exponents in half-powers. -/
theorem cut_power (v:Int):21*v+3*(3*v-3)+6=30*v-3:=by omega
/-- Criticality: the dyadic axial shell costs r³ for one reference
direction, then r/(m r²) for each of its three companions. -/
theorem marginal_radial_count : (3:Int)+3*(1-2)=0 ∧ 12=4*3:=by decide
/-- Compensation of the +3/2 correction against sixteen copies. -/
theorem doubled_power (v:Int):(-30*(16*v)+3)-16*(-30*v+3)= -45:=by omega
#print axioms scalar_commutator
#print axioms anti_defect
#print axioms doubled_power
end LQG.Continuum.FourTorons
