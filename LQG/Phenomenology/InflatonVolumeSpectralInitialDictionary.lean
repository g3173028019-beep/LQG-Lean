import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonVolumeSpectralInitialDictionary

/-! Exact original spectral volume recurrence and injection from
initial data. The actual compact local kernels and spectral dictionary
are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

theorem spectral_row (t tp O E prev cur nxt : R)
    (h:t*nxt+tp*prev+O*cur=E*cur) :
    t*nxt=(E-O)*cur-tp*prev := by grind

theorem spectral_row_backward (t tp O E prev cur nxt inv : R)
    (h:t*nxt+tp*prev+O*cur=E*cur) (hi:tp*inv=1) :
    prev=inv*((E-O)*cur-t*nxt) := by grind

theorem first_source_cyclic (a b ai chi f next : R)
    (h:chi=b*f+a*next) (ha:a*ai=1) :
    ai*(chi-b*f)=next := by grind

theorem zero_initial_propagation (t tp O E prev cur nxt : R)
    (h:t*nxt+tp*prev+O*cur=E*cur)
    (ht:t≠0) (hprev:prev=0) (hcur:cur=0) :
    nxt=0 := by
  have hi:=Field.mul_inv_cancel ht
  grind

theorem original_densitization_row (B Bi E f : R) (h:B*Bi=1) :
    B*(Bi*E*f)=E*f := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem positive_pair_gram (x y : R)
    (hx:0≤x^2) (hy:0≤y^2) : 0≤x^2+y^2 := by grind

end Ordered

#print axioms spectral_row
#print axioms spectral_row_backward
#print axioms zero_initial_propagation
#print axioms original_densitization_row
end LQG.Phenomenology.InflatonVolumeSpectralInitialDictionary
