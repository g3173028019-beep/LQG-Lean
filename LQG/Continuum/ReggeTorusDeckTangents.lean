import Init.Grind
/-! Algebraic content of homogeneous flat-torus deck generators and of the
physical DeWitt lapse row. Geometry and flat-family integration are in the
matching analytic note. No group representation or vacuum axiom is added. -/
namespace LQG.Continuum.ReggeTorusDeckTangents
open Lean Grind

structure Vec where
  x : Rat
  y : Rat
  z : Rat
def dot (p q : Vec) : Rat := p.x*q.x+p.y*q.y+p.z*q.z
def scale (a : Rat) (p : Vec) : Vec := ⟨a*p.x,a*p.y,a*p.z⟩
/-- Spatial part of [K_p,K_q](t,r). -/
def bracket (p q r : Vec) : Vec :=
  let pq:=scale (dot q r) p
  let qp:=scale (dot p r) q
  ⟨pq.x-qp.x,pq.y-qp.y,pq.z-qp.z⟩

theorem commute_iff_proportional_minors (p q : Vec) :
    (∀ r, (bracket p q r).x=0 ∧ (bracket p q r).y=0 ∧
        (bracket p q r).z=0) ↔
    (p.x*q.y=p.y*q.x ∧ p.x*q.z=p.z*q.x ∧ p.y*q.z=p.z*q.y) := by
  constructor
  · intro h
    have h1 := (h ⟨0,1,0⟩).1
    have h2 := (h ⟨0,0,1⟩).1
    have h3 := (h ⟨0,0,1⟩).2.1
    simp [bracket, dot, scale] at h1 h2 h3
    grind
  · rintro ⟨h1,h2,h3⟩ r
    simp only [bracket, scale, dot]
    grind

/-- Cubic signed-permutation invariants reduce to three parameters. Exact
rank-one holonomies fix two and the isotropic all-simplex calculation
fixes the third. -/
theorem calibrate_dewitt (A B C x y z xy xz yz : Rat)
    (axis : A=0) (tilted : 2*A+B+C=0) (iso : 3*A+3*B=1/2) :
    12*(A*(x^2+y^2+z^2)+B*(x*y+y*z+z*x)+C*(xy^2+xz^2+yz^2))
     =(x+y+z)^2-(x^2+y^2+z^2+2*(xy^2+xz^2+yz^2)) := by grind

theorem rank_one_null (k x y z : Rat) :
    (k*x^2+k*y^2+k*z^2)^2
    = (k*x^2)^2+(k*y^2)^2+(k*z^2)^2+
       2*((k*x*y)^2+(k*x*z)^2+(k*y*z)^2) := by grind

/-- The axis rates (2,2,-1) are DeWitt-null but not deck-flat. -/
theorem kasner_contrast :
    ((2+2-1:Rat)^2=2^2+2^2+(-1)^2) ∧
    (bracket ⟨2,0,0⟩ ⟨0,2,0⟩ ⟨0,1,0⟩).x = 4 := by decide +kernel

#print axioms commute_iff_proportional_minors
#print axioms calibrate_dewitt
end LQG.Continuum.ReggeTorusDeckTangents
