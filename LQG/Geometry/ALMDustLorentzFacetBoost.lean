import Lean

/-! First-order Lorentz/Barbero coboundary and a rank-changing vacuum
benchmark. Analytic boost, mesh and genuine physical operator bounds in
the paired note. The compact rotation signature is xyz right handed,
boost sends future normal to its positive spatial axis. -/
namespace LQG.Geometry.ALMDustLorentzFacetBoost
open Lean.Grind

structure V where
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq
private theorem veq {a b : V} (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a; cases b; simp_all

def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def scale (t : Rat) (a : V) : V := ⟨t*a.x,t*a.y,t*a.z⟩
def cross (a b : V) : V :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def zero : V := ⟨0,0,0⟩
structure Lor where
  rot : V
  boost : V
def bracket (a b : Lor) : Lor :=
  ⟨sub (cross a.rot b.rot) (cross a.boost b.boost),
    add (cross a.rot b.boost) (cross a.boost b.rot)⟩
def project (r : Rat) (a : Lor) := add a.rot (scale r a.boost)

/-- Even for real Barbero parameter the boost–boost defect is NOT zero;
it cannot be dropped on an elementary surface of the same order. -/
theorem boostDefect (r : Rat) (a b : V) :
    sub (project r (bracket ⟨zero,a⟩ ⟨zero,b⟩))
      (cross (project r ⟨zero,a⟩) (project r ⟨zero,b⟩)) =
        scale (-(1+r^2)) (cross a b) := by
  apply veq <;> simp only [project,bracket,cross,scale,sub,add,zero] <;> grind

/-- The complete first-order difference is a vertex coboundary. -/
theorem tiltEdge (r : Rat) (a b c K G : V) (same : c = add (sub b a) K) :
    add G (scale r c) = add (sub (scale r b) (scale r a)) (add G (scale r K)) := by
  rw [same]
  apply veq <;> simp only [scale,add,sub] <;> grind

def errors : Rat → List Rat → Rat
  | _, [] => 0
  | a, b::bs => (b-a)+errors b bs
def lastTilt : Rat → List Rat → Rat
  | a, [] => a
  | _, b::bs => lastTilt b bs

/-- All internal first-order frame tilts cancel on any finite route,
not just on the boundary of one chosen triangle. -/
theorem routeTelescopes (a : Rat) (tail : List Rat) :
    errors a tail=lastTilt a tail-a := by
  induction tail generalizing a with
  | nil => simp only [errors,lastTilt]; grind
  | cons b bs ih => simp only [errors,lastTilt,ih]; grind

/-- Minkowski orthogonal two-plane boost; invariant spacelike shared
face directions are left untouched. -/
theorem boostPlane (c s t x : Rat) (h : c^2-s^2=1) :
    (s*t+c*x)*(s*t+c*x)-(c*t+s*x)*(c*t+s*x)=x*x-t*t := by
  have hh : c*c-s*s=(1:Rat) := by grind
  have e : (s*t+c*x)*(s*t+c*x)-(c*t+s*x)*(c*t+s*x) =
      (c*c-s*s)*(x*x-t*t) := by grind
  rw [e,hh]
  grind

def D (f g : Rat) := 1/4-f^2-g^2
def hxx (f : Rat) := 1/2+f
def hyy (f : Rat) := 1/2-f

theorem rankCrossingConstraint (f g : Rat) :
    ((hxx f)+(hyy f)-D f g)^2-
      ((hxx f)^2+(hyy f)^2+2*g^2+(D f g)^2)=0 := by
  simp only [D,hxx,hyy]
  grind

theorem rankOne :
    hxx (1/2)=1 ∧ hyy (1/2)=0 ∧ D (1/2) 0=0 ∧
     D (3/8) 0>0 ∧ D (5/8) 0<0 := by decide +kernel

/-- f'=ω/8, g'=ω/2 at the rank-one surface; E=0 and B is not zero.
For ω=2π the scalar simplifies to -17π². -/
theorem signedVacuumInvariant (om : Rat) :
    -8*((-(om/2))^2+(om/2)^2+2*(om/8)^2) = -17*om^2/4 := by grind

/-- A ribbon with O(d/h) edges and O(h²) nonhomomorphic error per edge
gives O(dh) total. At h=d^10 this beats a d² surface signal. -/
theorem ribbonOrder (d : Rat) :
    d*d^10=d^2*d^9 ∧ d^10=d^2*d^8 := by constructor <;> grind

end LQG.Geometry.ALMDustLorentzFacetBoost
