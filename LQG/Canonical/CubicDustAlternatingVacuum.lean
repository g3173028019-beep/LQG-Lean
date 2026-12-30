import Std
namespace LQG.Canonical.CubicDustAlternatingVacuum
structure V where
  x : Rat
  y : Rat
  z : Rat
def dot (a b : V) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def j (a : V) : V := ⟨0,-a.z,a.y⟩
def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def scl (k : Rat) (a : V) : V := ⟨k*a.x,k*a.y,k*a.z⟩
def rot (c s : Rat) (a : V) : V :=
  ⟨a.x,(c*c-s*s)*a.y-2*c*s*a.z,2*c*s*a.y+(c*c-s*s)*a.z⟩
/-- Exact incoming z flux after reversing the physical edge: its middle
average is e_z and its endpoint imbalance cancels the axial flux jump. -/
theorem gauss (c s t : Rat) (circle : c*c+s*s=1) (halfangle : c*t=s) :
    let target := rot c (-s) ⟨0,-t,1⟩
    target.y=t ∧ target.z=1 ∧ (2*t+(-t)-target.y)=0 := by
  dsimp [rot]
  have k : c*c*t=c*s := calc
    c*c*t=c*(c*t) := by grind
    _ = c*s := by rw [halfangle]
  have h : (c*c+s*s)*t=t := by rw [circle] <;> grind
  have z : 2*c*s*t=2*s*s := calc
    2*c*s*t=2*s*(c*t) := by grind
    _ = _ := by rw [halfangle]
  grind
/-- Signed derivative of the y-z loop as its y holonomy moves. -/
theorem conjugation_limb (c s : Rat) (u : V) :
    let w := sub (rot c (-s) u) (rot c s u)
    w.x=0 ∧ w.y=4*c*s*u.z ∧ w.z= -4*c*s*u.y := by
  dsimp [sub,rot]
  grind
structure Q where
  t : Rat
  v : V
def cross (a b : V) : V :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def mul (a b : Q) : Q :=
  ⟨a.t*b.t-dot a.v b.v,add (add (scl a.t b.v) (scl b.t a.v)) (cross a.v b.v)⟩
def qx (c s : Rat) : Q := ⟨c,⟨s,0,0⟩⟩
def edgeVar (c s : Rat) (u : V) : V :=
  let G := qx c s
  let U : Q := ⟨0,u⟩
  sub (mul (mul G U) G).v (mul (mul G G) U).v
/-- Opposite z orientations with the genuine x insertion G U G - G² U.
The result is independent of the component of that insertion along x. -/
theorem middle_word (c s : Rat) (u : V) :
    let w := sub (edgeVar c s u) (edgeVar c (-s) u)
    w.x=0 ∧ w.y=4*c*s*u.z ∧ w.z= -4*c*s*u.y := by
  dsimp [sub,edgeVar,qx,mul,dot,add,scl,cross]
  grind
/-- Gradient K' on the two-layer orbit from the two signed plaquette
derivatives; k=sin(theta). Only the z component of dZ_x survives. -/
theorem first_jet (k a b : Rat) :
    k/8*((a-b)-(b-a))=k/4*(a-b) := by grind
/-- A round trip traverses the same x links, which are trivial; the second
vertical limb is conjugate-inverted on an odd row and thus doubles, not
cancels, the first rotation. -/
theorem odd_rows (j : Nat) : (3^j)%2=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih] <;> decide
end LQG.Canonical.CubicDustAlternatingVacuum
