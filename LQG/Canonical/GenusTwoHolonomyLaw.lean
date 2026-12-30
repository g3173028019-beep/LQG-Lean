import Std
namespace LQG.Canonical.GenusTwoHolonomyLaw
open Lean.Grind Std
def dim : Nat→Nat
 | 0=>0
 | 1=>0
 | n+2=>dim n+(n+1)^2
theorem dimLaw : ∀ r:Nat,6*dim r+r=r^3
 | 0 => by decide
 | 1 => by decide
 | n+2 => by have h:=dimLaw n; rw [dim]; grind
theorem layerRange (r t j:Nat)(h:2*t+1<r): j<r-(2*t+1) ↔ (t<t+1+j ∧ (t+1+j)+t<r) := by omega
theorem layerCover (r t m:Nat)(a:t<m)(b:m+t<r):∃ j, j<r-(2*t+1) ∧ m=t+1+j := by
 exact ⟨m-(t+1),by omega,by omega⟩
variable {R:Type} [Field R]
theorem axisRange (c s u:R)(h:c^2+s^2=1):1-(c^2+s^2*u)=s^2*(1-u) := by grind
#print axioms dimLaw
#print axioms layerCover
end LQG.Canonical.GenusTwoHolonomyLaw
