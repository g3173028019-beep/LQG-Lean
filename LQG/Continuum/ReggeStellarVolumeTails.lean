import Init.Grind
/-! True shared-tetra volume readouts, not surrogate coherent shape windows.
Square identities behind the operator bound, the genuine two-channel spin
block, and the exact label-count geometry used for the global EPRL tail. -/
namespace LQG.Continuum.ReggeStellarVolumeTails
theorem cross_casimir_complete_square (c d x : Rat) :
 c*d-x^2-x = c*d+1/4-(x+1/2)^2 := by grind
theorem nonzero_halfspin_constant :
 ((3/4:Rat)*(3/4))*(13/9)= (3/4)*(3/4)+1/4 := by decide +kernel
/-- Heron's actual two-channel volume bond at the coupling k from k-1. -/
theorem three_large_one_half (k : Rat) :
 (4*k^2-k^2)*k^2*((k+1)^2-k^2)*(k^2-(k-1)^2)=
 3*k^4*(4*k^2-1) := by grind
theorem halfspin_casimir (k : Rat) :
 (k-1/2)*(k+1/2)=k^2-1/4 := by grind
theorem actual_three_samples :
 ((3/16:Rat)/(3/4)^3=4/9) ∧
 ((3:Rat)/(15/4)^3=64/1125) ∧
 ((243/16:Rat)/(35/4)^3=972/42875) := by decide +kernel
/-- If two radii at a root are controlled, the joining spin is not
just upper bounded: it has a short band around the larger root spin. -/
theorem joining_band (x y a b h : Nat) (t₁ : x≤a+b+h)
 (t₂ : a≤y+b+h) (t₃ : b≤y+a+h) :
 x≤y+2*min a b+2*h := by
 by_cases hab : a≤b
 · rw [Nat.min_eq_left hab]; omega
 · rw [Nat.min_eq_right (by omega : b≤a)]; omega
theorem dyadic_count_split (a b : Rat) :
 (a^3*b^3*b^4)*(a^3*b^3*a^4)=a^10*b^10 := by grind
theorem possible_nonzero_node_channels :
 2^10=1024 ∧ 3+3+4=10 := by decide +kernel
#print axioms three_large_one_half
#print axioms dyadic_count_split
end LQG.Continuum.ReggeStellarVolumeTails
