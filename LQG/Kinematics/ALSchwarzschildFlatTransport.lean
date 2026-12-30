import LQG.Kinematics.ALTTKasnerStapleWilson

/-! Explicit real-quaternion spin frame for the Schwarzschild C=1
spatial collar. Its Maurer-Cartan derivative is the actual connection.
All finite path transports, at arbitrary vertices and subdivisions,
telescope to the same endpoint formula, including every closed loop. -/
namespace LQG.Kinematics.SchwarzschildFlatTransport
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

private theorem veq {v w : V R} (hx:v.x=w.x) (hy:v.y=w.y) (hz:v.z=w.z) : v=w := by
  cases v
  cases w
  simp_all
private theorem qeq {v w : Q R} (hs:v.s=w.s) (hv:v.v=w.v) : v=w := by
  cases v
  cases w
  simp_all

def idQ : Q R := ⟨1,⟨0,0,0⟩⟩
def unit (q : Q R) := q.s^2+dot q.v q.v=1
def frame (c d : R) (n : V R) : Q R := ⟨c,scale d n⟩

theorem frame_unit (c d : R) (n : V R) (h:c^2+d^2=1) (hn:dot n n=1) :
    unit (frame c d n) := by
  dsimp [unit,frame,dot,scale] at *
  grind

/-- This is 2*g^{-1} dg along an arbitrary radial/angular tangent.
s=c²−d² and gamma*u=2cd. lambda=gamma*k*dρ. Tangent condition is
n·v=0, not an unrestricted ambient radial increment. -/
theorem maurer_cartan (c d lam : R) (n v : V R)
    (ang:c^2+d^2=1) (sphere:dot n n=1) (tang:dot n v=0) :
    mul (cj (frame c d n)) ⟨-d*lam,plus (scale (c*lam) n) (scale (2*d) v)⟩
      = (⟨0,plus (plus (scale lam n) (scale (2*c*d) v))
              (scale (c^2-d^2-1) (cross n v))⟩ : Q R) := by
  apply qeq
  · dsimp [mul,cj,frame,plus,scale,dot] at *
    grind
  · apply veq <;> dsimp [mul,cj,frame,plus,scale,cross,dot] at * <;> grind

/-- On the actual C=1 collar with u'=s*k and s'=-gamma²*k*u,
the phase derivative is gamma*k. -/
theorem radial_angle (s u up sp k gam : R) (ang:s^2+gam^2*u^2=1)
    (cod:up=s*k) (flat:sp= -gam^2*k*u) :
    gam*(s*up-u*sp)=gam*k := by grind

theorem assocQ (a b c : Q R) : mul (mul a b) c=mul a (mul b c) := by
  apply qeq
  · dsimp [mul,plus,scale,dot,cross]
    grind
  · apply veq <;> dsimp [mul,plus,scale,dot,cross] <;> grind

theorem neutralL (a : Q R) : mul idQ a=a := by
  apply qeq
  · dsimp [idQ,mul,dot]; grind
  · apply veq <;> dsimp [idQ,mul,plus,scale,cross] <;> grind

theorem neutralR (a : Q R) : mul a idQ=a := by
  apply qeq
  · dsimp [idQ,mul,dot]; grind
  · apply veq <;> dsimp [idQ,mul,plus,scale,cross] <;> grind

theorem invPair (a : Q R) (h:unit a) : mul a (cj a)=idQ ∧ mul (cj a) a=idQ := by
  constructor <;> apply qeq
  · dsimp [unit,idQ,mul,cj,scale,dot] at *; grind
  · apply veq <;> dsimp [idQ,mul,cj,plus,scale,cross] <;> grind
  · dsimp [unit,idQ,mul,cj,scale,dot] at *; grind
  · apply veq <;> dsimp [idQ,mul,cj,plus,scale,cross] <;> grind

variable {X : Type}
def segment (f : X→Q R) (p q : X) := mul (cj (f p)) (f q)
def transport (f : X→Q R) : X → List X → Q R
  | _,[]=>idQ
  | p,q::qs=>mul (segment f p q) (transport f q qs)
def endpoint : X → List X → X
  | p,[]=>p
  | _,q::qs=>endpoint q qs

theorem compose_segment (f : X→Q R) (hu:∀p,unit (f p)) (p q r : X) :
    mul (segment f p q) (segment f q r)=segment f p r := by
  unfold segment
  rw [assocQ (cj (f p)),←assocQ (f q), (invPair (f q) (hu q)).1,neutralL]

/-- Arbitrary number of subdivisions, no finiteness bound or special
word/cell shape; in particular every loop returns exactly the identity. -/
theorem endpoint_only (f : X→Q R) (hu:∀p,unit (f p)) (p : X) (qs : List X) :
    transport f p qs=segment f p (endpoint p qs) := by
  induction qs generalizing p with
  | nil => exact (invPair (f p) (hu p)).2.symm
  | cons q qs ih =>
    dsimp [transport,endpoint]
    rw [ih q,compose_segment f hu]

theorem all_closed (f : X→Q R) (hu:∀p,unit (f p)) (p : X) (qs : List X)
    (close:endpoint p qs=p) : transport f p qs=idQ := by
  rw [endpoint_only f hu,close]
  exact (invPair (f p) (hu p)).2

#print axioms maurer_cartan
#print axioms radial_angle
#print axioms endpoint_only
#print axioms all_closed
end LQG.Kinematics.SchwarzschildFlatTransport
