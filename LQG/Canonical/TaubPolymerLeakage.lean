import Std
namespace LQG.Canonical.TaubPolymerLeakage

def six (a b : Rat) : List (Rat × Rat) := [(a,b),(a,1),(b,a),(b,1),(1,a),(1,b)]
def hits (r a b : Rat) : Nat := ((six a b).filter (fun z => r*z.1 == z.2)).length
def upper (v r : Rat) : Nat := hits r ((v+4)/(v+2)) ((v+2)/v)
def lower (v r : Rat) : Nat := hits r ((v-4)/(v-2)) ((v-2)/v)
def backUp (v r : Rat) : Nat := hits r (v/(v+2)) ((v+2)/v)
def backDown (v r : Rat) : Nat := hits r (v/(v-2)) ((v-2)/v)

theorem exact_interior : (upper 8 (16/9), lower 8 (16/9), backUp 8 (16/9), backDown 8 (16/9)) = (0,0,0,1) := by decide +kernel
theorem exact_edge : (upper 4 4, backUp 4 4, backDown 4 4, lower 8 (3/2)) = (0,0,1,1) := by decide +kernel

theorem upper_vs_return (z : Nat) :
    (z+6)^4 = ((z+4)*(z+8))^2 + (8*z^2+96*z+272) := by grind

theorem lower_vs_return (z : Nat) :
    (z+6)^2*(z+2) = (z+4)^3 + (2*z^2+12*z+8) := by grind

theorem upper_strict (z : Nat) : ((z+4)*(z+8))^2 < (z+6)^4 := by
  have h := upper_vs_return z
  omega

theorem lower_strict (z : Nat) : (z+4)^3 < (z+6)^2*(z+2) := by
  have h := lower_vs_return z
  omega

theorem adjacent_strict (v : Nat) : v*(v+4) < (v+2)^2 := by
  have h : (v+2)^2 = v*(v+4)+4 := by grind
  omega
end LQG.Canonical.TaubPolymerLeakage
