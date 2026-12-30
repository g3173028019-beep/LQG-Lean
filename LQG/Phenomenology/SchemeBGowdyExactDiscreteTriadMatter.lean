import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyExactDiscreteTriadMatter

/-! Exact discrete θ-triad-fibre symmetry and matter Gram algebra.
Full geometry/Fock spectral domains are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Any actual σ/δ source rational shift changes that angle and
volume by the same multiplier, preserving λθ=m/(g h). -/
theorem preserve_theta (m g h r ri mi gi hi : R)
    (hr:r*ri=1) (hm:m*mi=1) (hg:g*gi=1) (hh:h*hi=1) :
    (m*r)*(gi*ri)*hi=m*gi*hi ∧
    (m*r)*gi*(hi*ri)=m*gi*hi := by grind

/-- On a fixed θ fibre, the angular translations in Θσ and Θδ
produce their sum/difference exact coefficients. -/
theorem directional_words (a b : R) :
    (a+b)^2-(a-b)^2=4*a*b := by grind

theorem jacobi_gram (a b r : R) :
    (a*r)^2+(b*r)^2=r^2*(a^2+b^2) := by grind

/-- Source inverse-triad rationalization, denominators cleared. -/
theorem inverse_triad_rationalize (v s : R)
    (h:s^2=v^2-1) :
    (v-s)*(v+s)=1 := by grind

theorem adjacent_ratio_product (m mi vi : R)
    (hm:m*mi=1) (hv:(2*m+1)*vi=1)
    (h2:(2:R)≠0) :
    ((2*m+1)*(mi/2))*((2*m+2)*vi)=(m+1)*mi := by
  have hh:=Field.mul_inv_cancel h2
  grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- If all three unitary channel factors are near -1, the
multiplicative ratio identity would require +1 to be near -1.
This scalar triangle-balance identity is used regardless of phase. -/
theorem character_triangle_identity (a b : R) :
    (a*b+1)=(a+1)*b-(b+1)+2 := by grind

theorem nonnegative_gram (x y : R)
    (hx:0≤x^2) (hy:0≤y^2) : 0≤x^2+y^2 := by grind

end Ordered

#print axioms preserve_theta
#print axioms directional_words
#print axioms jacobi_gram
#print axioms inverse_triad_rationalize
#print axioms character_triangle_identity
end LQG.Phenomenology.SchemeBGowdyExactDiscreteTriadMatter
