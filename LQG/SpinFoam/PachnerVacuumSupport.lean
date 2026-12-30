import Std
namespace LQG.SpinFoam.PachnerVacuumSupport
structure TriangleLabels (A : Type) where
  d : A→A→Nat
  z : ∀ a, d a a=0
  flip : ∀ a b, d a b=d b a
  tri : ∀ a b c, d a c≤d a b+d b c
theorem zeroEquivalence {A : Type} (s : TriangleLabels A) : Equivalence (fun a b=>s.d a b=0) := by
  refine ⟨s.z, ?_, ?_⟩
  · intro a b h;rw [s.flip b a,h]
  · intro a b c h k;have t:=s.tri a b c;omega
theorem equalRows {A : Type} (s : TriangleLabels A) {a b : A} (h : s.d a b=0) (c : A) : s.d a c=s.d b c := by
  have u:=s.tri a b c
  have v:=s.tri b a c
  have w:=s.flip b a
  omega
def extendPart (xs : List Nat) := (List.range ((xs.foldl Nat.max 0)+2)).map (fun n=>n::xs)
def partitions : Nat→List (List Nat)
  | 0=>[[0]]
  | n+1=>(partitions n).flatMap extendPart
private def edge (a b : Nat) : Nat := if a=b then 0 else 1
private def act (a b c : Nat) : Nat := if a=b ∧ b=c then 0 else 1
private def score (a b c d : Nat) : Nat :=
  let ms := [edge a b+edge c d, edge a c+edge b d, edge a d+edge b c]
  let positive := ms.filter (fun n=>n != 0)
  let h := if positive.isEmpty then 0 else positive.foldl Nat.min 2
  act a b c+act a b d+act a c d+act b c d+h
private def record : List Nat→Nat×Nat
  | [a,b,c,d,e] =>
    (edge a b+edge a c+edge a d+edge a e+edge b c+edge b d+edge b e+edge c d+edge c e+edge d e,
     score b c d e+score a c d e+score a b d e+score a b c e+score a b c d)
  | _ => (0,0)
def histogram := (partitions 4).map record
def count (p : Nat×Nat) := (histogram.filter (fun v=>v==p)).length
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem allFiveVacuumSupports : histogram.length=52 ∧ count (0,0)=1 ∧ count (4,16)=5 ∧ count (6,26)=10 ∧ count (7,23)=10 ∧ count (8,26)=15 ∧ count (9,27)=10 ∧ count (10,30)=1 := by decide +kernel
#print axioms allFiveVacuumSupports
end LQG.SpinFoam.PachnerVacuumSupport
