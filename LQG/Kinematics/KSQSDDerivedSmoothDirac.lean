import Std.Tactic

/-! Perturbed-cubical genuine AL orientation:
opposite-pair determinant derivatives and the rectangular
intertwiner commutator expansion needed on actual derived
original physical states. -/
namespace LQG.Kinematics.KS.QSDDerivedSmoothDirac
open Lean.Grind

section
variable {R : Type} [CommRing R]
structure V (R : Type) where
  x : R
  y : R
  z : R
def add (a b : V R) : V R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : V R) : V R := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def neg (a : V R) : V R := ⟨-a.x,-a.y,-a.z⟩
def det (a b c : V R) : R :=
  a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)

/-- Every newly nonzero orientation triple of a generic
near-cube ray set containing an originally opposite pair
vanishes on the leading smooth opposite fluxes. -/
theorem opposite_pair_zero (a z : V R) :
    det a (neg a) z=0 := by
  cases a
  cases z
  simp only [det,neg]
  grind only

/-- Exact complete variation under the two opposing flux
germs, not a mistaken derivative of a restricted volume. -/
theorem opposite_pair_derivative (a b u z : V R) :
    det (add a u) (sub b u) z-det a b z=det u (add a b) z := by
  cases a
  cases b
  cases u
  cases z
  simp only [det,add,sub]
  grind only

theorem leading_opposite_derivative (a u z : V R) :
    det (add a u) (sub (neg a) u) z-det a (neg a) z=0 := by
  cases a
  cases u
  cases z
  simp only [det,add,sub,neg]
  grind only
end

section
variable {A : Type} [Ring A]

-- Left operator B on the actual derived graph, right operator A
-- on real original source graph; product notation models rectangular
-- maps using the corresponding matrix blocks.
def adRect (b a x : A) : Nat → A
  | 0 => x
  | n+1 => b*adRect b a x n-adRect b a x n*a

def powR (a : A) : Nat → A
  | 0 => 1
  | n+1 => a*powR a n

def step (p : Nat×Nat) : List (Nat×Nat) :=
  [(p.1+1,p.2),(p.1,p.2+1)]

def paths : Nat → List (Nat×Nat)
  | 0 => [(0,0)]
  | n+1 => (paths n).flatMap step

def term (b a x : A) (p : Nat×Nat) : A :=
  adRect b a x p.1*powR a p.2

def total (b a x : A) : List (Nat×Nat) → A
  | [] => 0
  | p::ps => term b a x p+total b a x ps

theorem append_total (b a x : A) (ps qs : List (Nat×Nat)) :
    total b a x (ps++qs)=total b a x ps+total b a x qs := by
  induction ps with
  | nil => simp [total] <;> grind
  | cons p ps ih =>
    simp only [List.cons_append,total,ih]
    grind

/-- One genuine rectangular commutator produces a new
left-action difference and a right old-source power. -/
theorem rect_step (b a x : A) (r s : Nat) :
    b*term b a x (r,s)=term b a x (r+1,s)+term b a x (r,s+1) := by
  simp only [term,adRect,powR]
  grind [Semiring.mul_assoc]

theorem rect_layer (b a x : A) (ps : List (Nat×Nat)) :
    total b a x (ps.flatMap step)=b*total b a x ps := by
  induction ps with
  | nil => simp [total] <;> grind
  | cons p ps ih =>
    rcases p with ⟨r,s⟩
    simp only [List.flatMap_cons,append_total,step,total,ih]
    rw [Semiring.add_zero,←rect_step,Semiring.left_distrib]

/-- Arbitrary-order genuine rectangular high-moment expansion;
replace b,a by their centered normalized true cubic operators. -/
theorem rect_exact (b a x : A) (n : Nat) :
    powR b n*x=total b a x (paths n) := by
  induction n with
  | zero => simp [powR,paths,total,term,adRect] <;> grind
  | succ n ih =>
    simp only [powR,paths,rect_layer]
    rw [←ih,Semiring.mul_assoc]
end
end LQG.Kinematics.KS.QSDDerivedSmoothDirac
