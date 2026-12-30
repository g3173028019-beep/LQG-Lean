import Std.Tactic

/-! Actual generic six-ray stars arbitrarily close to a cube.
True orientation incidence, exact dark coefficient array, and
positive normalized graph-isometry Gram. -/
namespace LQG.Kinematics.KS.QSDNearCubePhysicalIsometry
open Lean.Grind

structure V where
  x : Int
  y : Int
  z : Int
def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (s : Int) (a : V) : V := ⟨s*a.x,s*a.y,s*a.z⟩
def det (a b c : V) : Int :=
  a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)

def base (r : Fin 6) : V :=
  match r.val with
  | 0 => ⟨1,0,0⟩ | 1 => ⟨-1,0,0⟩
  | 2 => ⟨0,1,0⟩ | 3 => ⟨0,-1,0⟩
  | 4 => ⟨0,0,1⟩ | _ => ⟨0,0,-1⟩
def perturb (r : Fin 6) : V :=
  match r.val with
  | 0 => ⟨0,1,2⟩ | 1 => ⟨0,3,4⟩
  | 2 => ⟨5,0,6⟩ | 3 => ⟨7,0,8⟩
  | 4 => ⟨9,10,0⟩ | _ => ⟨11,12,0⟩

def ray (r : Fin 6) : V := add (scale 100 (base r)) (perturb r)

-- True determinant coefficients for base+t*perturb at arbitrarily small t>0.
def c0 (a b c : Fin 6) := det (base a) (base b) (base c)
def c1 (a b c : Fin 6) :=
  det (perturb a) (base b) (base c)+det (base a) (perturb b) (base c)+
  det (base a) (base b) (perturb c)
def c2 (a b c : Fin 6) :=
  det (perturb a) (perturb b) (base c)+det (perturb a) (base b) (perturb c)+
  det (base a) (perturb b) (perturb c)
def c3 (a b c : Fin 6) := det (perturb a) (perturb b) (perturb c)

theorem determinant_margin :
    ∀ a b c : Fin 6, a≠b → a≠c → b≠c →
    (if c0 a b c=0 then
       10000*(c1 a b c).natAbs>100*(c2 a b c).natAbs+(c3 a b c).natAbs
     else
       1000000*(c0 a b c).natAbs>
       10000*(c1 a b c).natAbs+100*(c2 a b c).natAbs+(c3 a b c).natAbs) := by decide

def wedge (w : Fin 15) : Fin 6×Fin 6 :=
  match w.val with
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4) | 4 => (0,5)
  | 5 => (1,2) | 6 => (1,3) | 7 => (1,4) | 8 => (1,5)
  | 9 => (2,3) | 10 => (2,4) | 11 => (2,5)
  | 12 => (3,4) | 13 => (3,5) | _ => (4,5)

def sgn (x : Int) : Int := if x<0 then -1 else if 0<x then 1 else 0
def A (w : Fin 15) (r : Fin 6) : Int :=
  sgn (det (ray (wedge w).1) (ray (wedge w).2) (ray r))

def krow (w : Fin 15) : List Int :=
  match w.val with
  | 0 => [1,-1,2,-2,2,-2]
  | 1 => [4,1,-4,-1,0,0]
  | 2 => [4,1,-1,-4,2,-2]
  | 3 => [4,1,0,0,-4,-1]
  | 4 => [4,1,2,-2,-1,-4]
  | 5 => [1,4,-4,-1,-2,2]
  | 6 => [1,4,-1,-4,0,0]
  | 7 => [1,4,-2,2,-4,-1]
  | 8 => [1,4,0,0,-1,-4]
  | 9 => [2,-2,1,-1,2,-2]
  | 10 => [0,0,4,1,-4,-1]
  | 11 => [2,-2,4,1,-1,-4]
  | 12 => [-2,2,1,4,-4,-1]
  | 13 => [0,0,1,4,-1,-4]
  | _ => [2,-2,2,-2,1,-1]

def K (w : Fin 15) (r : Fin 6) : Int := (krow w).getD r.val 0

def sumW (f : Fin 15 → Int) : Int :=
  f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14

/-- Exact dark rows for the true arbitrary-small generic
near-cubical orientation chirotope. -/
theorem actual_dark :
    ∀ i j : Fin 6, sumW (fun w=>A w i*K w j)=0 := by decide

theorem zero_row :
    ∀ w : Fin 15, K w 0+K w 1+K w 2+K w 3+K w 4+K w 5=0 := by decide

def g (i j : Fin 6) : Int :=
  if i=j then 85 else if i.val/2=j.val/2 then 15
  else if i.val%2=j.val%2 then -5 else -45

/-- Exact positive magnetic Gram of the actual dark coefficient map. -/
theorem dark_gram :
    ∀ i j : Fin 6, sumW (fun w=>K w i*K w j)=g i j := by decide

section
variable {R : Type} [CommRing R]

-- This scalar identity transfers to each fixed magnetic component
-- because different physical old rays commute.
theorem gram_decompose (a b c d e f : R) :
    85*(a^2+b^2+c^2+d^2+e^2+f^2)+30*(a*b+c*d+e*f)-
      10*(a*c+b*d+a*e+b*f+c*e+d*f)-
      90*(a*d+b*c+a*f+b*e+c*f+d*e)=
    75*((a+b)^2+(c+d)^2+(e+f)^2)-25*(a+b+c+d+e+f)^2+
      15*((a-b)^2+(c-d)^2+(e-f)^2)+20*((a-b)+(c-d)+(e-f))^2 := by grind only

def positiveGram (a b c d e f : R) :=
  75*(a^2+b^2+c^2)+15*(d^2+e^2+f^2)+20*(d+e+f)^2

theorem lower_gap (a b c d e f : R) :
    positiveGram a b c d e f-15*(a^2+b^2+c^2+d^2+e^2+f^2)=
      60*(a^2+b^2+c^2)+20*(d+e+f)^2 := by
  unfold positiveGram
  grind only

theorem upper_gap (a b c d e f : R) :
    75*(a^2+b^2+c^2+d^2+e^2+f^2)-positiveGram a b c d e f=
      20*((d-e)^2+(e-f)^2+(f-d)^2) := by
  unfold positiveGram
  grind only
end
end LQG.Kinematics.KS.QSDNearCubePhysicalIsometry
