import Std.Tactic

/-! Tetrahedral proper/improper sign cancels with up to two prescribed
images. These finite identities fix all *labelled one-face* measurement
laws while enabling four independent velocities; distinct full labelled
four-face correlations are not equated. -/
namespace LQG.Kinematics.KS.QSDIndistinguishableInitialAreaData
open Lean.Grind

structure Perm where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq

def image (p : Perm) : Nat → Nat
  | 0 => p.a | 1 => p.b | 2 => p.c | _ => p.d
def permutations : List Perm :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
  (List.range 4).flatMap fun c => (List.range 4).flatMap fun d =>
  if a==b || a==c || a==d || b==c || b==d || c==d then [] else [⟨a,b,c,d⟩]
def invOne (a b : Nat) : Nat := if a>b then 1 else 0
def sign (p : Perm) : Int :=
  let n:=invOne p.a p.b+invOne p.a p.c+invOne p.a p.d+
         invOne p.b p.c+invOne p.b p.d+invOne p.c p.d
  if n%2==0 then 1 else -1
def signedTwo (i a j b : Nat) : Int := (permutations.map (fun p =>
  if image p i==a && image p j==b then sign p else 0)).sum
def twice (i a j b : Nat) : Nat := (permutations.filter (fun p =>
  image p i==a && image p j==b)).length

theorem size_and_parity :
    permutations.length=24 ∧ (permutations.map sign).sum=0 := by decide

theorem cancel_two_prescribed_images :
    (List.range 4).all (fun i => (List.range 4).all (fun a =>
      (List.range 4).all (fun j => (List.range 4).all (fun b =>
        signedTwo i a j b==0)))) = true := by decide

/-- One fixed source image has six possible relabelings; a compatible
second distinct image leaves exactly two, one of each parity. -/
theorem ordered_pair_counts :
    (List.range 4).all (fun i => (List.range 4).all (fun a =>
      (List.range 4).all (fun j => (List.range 4).all (fun b =>
        twice i a j b == (if i==j then (if a==b then 6 else 0)
                          else (if a==b then 0 else 2)))))) = true := by decide

section
variable {R : Type} [CommRing R]

/-- Denominator-cleared orbit covariance. Equal index contributes the
sum of four squares six times; unequal index contributes every ordered
distinct pair twice. Their difference determines the shear eigenvalue. -/
theorem tetrahedral_second_moment (a b c d : R) :
    6*(a^2+b^2+c^2+d^2)-4*(a*b+a*c+a*d+b*c+b*d+c*d)=
      2*((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2) := by grind

/-- The trace eigenvalue, unlike the shear part, only sees the sum
of rates of the underlying positive preparation. -/
theorem tetrahedral_trace_moment (a b c d : R) :
    6*(a^2+b^2+c^2+d^2)+12*(a*b+a*c+a*d+b*c+b*d+c*d)=
      6*(a+b+c+d)^2 := by grind
end
end LQG.Kinematics.KS.QSDIndistinguishableInitialAreaData
