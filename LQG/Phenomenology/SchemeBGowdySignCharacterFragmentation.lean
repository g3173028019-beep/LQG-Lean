import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdySignCharacterFragmentation

/-! Exact signed rational-character two-step source link factors.
Finite-component graph and full Fock operator conclusions are
analytical in the associated note. -/

section Field
variable {R : Type} [Field R]

theorem mixed_sign_links (r s : R) (hr:r^2=1) (hs:s= -r) :
    (1+r)*(1+s)=0 ∧ (r-1)*(s-1)=0 := by grind

theorem same_positive_links (r s : R) (h1:r=1) (h2:s=1) :
    (1+r)*(1+s)=4 ∧ (r-1)*(s-1)=0 := by grind

theorem same_negative_links (r s : R) (h1:r= -1) (h2:s= -1) :
    (1+r)*(1+s)=0 ∧ (r-1)*(s-1)=4 := by grind

theorem endpoint_sign_change
    (m mm n r s : R)
    (hn:n^2=1)
    (hr:r=m*n) (hs:s=n*mm) (hm:m^2=1) (hmm:mm= -m) :
    r^2=1 ∧ s= -r := by grind

theorem multiplicative_odd_prime_barrier (chiP chiM chiPM : R)
    (hp:chiP= -1) (hm:chiPM=chiP*chiM) :
    chiPM= -chiM := by grind

theorem no_barrier_odd_endpoints
    (m n p r s : R)
    (hn:n^2=1)
    (hr:r=m*n) (hs:s=n*p)
    (he:r=s) : m=p := by grind

end Field

#print axioms mixed_sign_links
#print axioms endpoint_sign_change
#print axioms no_barrier_odd_endpoints
end LQG.Phenomenology.SchemeBGowdySignCharacterFragmentation
