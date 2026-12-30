import Std
namespace LQG.SpinFoam.Nonmelonic
abbrev Vertex := Fin 5
def crossing (s : Vertex → Bool) (a b : Vertex) : Nat := if s a = s b then 0 else 1
def low (s : Vertex → Bool) := crossing s 0 1 + crossing s 0 4 + crossing s 2 3
def high (s : Vertex → Bool) := crossing s 0 2 + crossing s 0 3 + crossing s 1 2 + crossing s 1 3 + crossing s 1 4 + crossing s 2 4 + crossing s 3 4
def labels (a b c d e : Bool) (i : Vertex) : Bool :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else if i.val = 3 then d else e
def mixed (a b c d e : Bool) : Bool := !(a == b && a == c && a == d && a == e)
theorem endpointCuts : ∀ a b c d e : Bool, mixed a b c d e = true →
    6 ≤ 3 * low (labels a b c d e) + high (labels a b c d e) ∧
      0 < high (labels a b c d e) := by decide +kernel
theorem worstCut : mixed false true false false false = true ∧
    3 * low (labels false true false false false) + high (labels false true false false false) = 6 := by decide +kernel
theorem boundaryStrict {lo hi a b : Nat} (h : 6 ≤ 3*lo+hi) (hh : 0<hi) (hm : b=3*a) (ha : 0<a) : 2*b ≤ b*lo+a*hi := by
  subst b
  have t := Nat.mul_le_mul_left a h
  simpa [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using t
end LQG.SpinFoam.Nonmelonic
