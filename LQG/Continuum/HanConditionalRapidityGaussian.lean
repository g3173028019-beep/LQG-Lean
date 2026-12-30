import Std
/-! The actual one-site conditional Gaussian precision for Han's seven
pinned boosts. Contrast the two genuinely different physical incidence
classes: opposite half-slots and half-slots on different axes. -/
namespace LQG.Continuum.ConditionalRapidity
open Lean.Grind Std
/-- Slot 0 is pinned; physical slots 1..7 index this reduced matrix. -/
def L (i j:Fin 7):Int:=
 if i=j then 6 else if (i.val+1)/2=(j.val+1)/2 then 0 else -1
/-- Forty-eight times inverse of the actual reduced degree-six link
Laplacian, not an independent seven-diagonal Gaussian. -/
def M (i j:Fin 7):Int:=
 if i=j then (if i=0 then 16 else 14)
 else if i=0 || j=0 then 8
 else if (i.val+1)/2=(j.val+1)/2 then 6 else 7
def axes:List (Fin 7):=[0,1,2,3,4,5,6]
def entry (A B:Fin 7→Fin 7→Int)(i j:Fin 7):Int:=
 (axes.map (fun k=>A i k*B k j)).sum
theorem inverse : ∀i j:Fin 7,entry L M i j=(if i=j then 48 else 0) ∧
 entry M L i j=(if i=j then 48 else 0):=by decide +kernel
def extended (i j:Fin 8):Int:=
 if hi:i.val=0 then 0 else if hj:j.val=0 then 0 else
 M ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩
theorem measured_variance : ∀i j:Fin 8,i≠j →
 extended i i+extended j j-2*extended i j =
 (if i.val/2=j.val/2 then 16 else 14):=by decide +kernel
variable {R:Type} [CommRing R]
/-- If the ORIGINAL compact links (rather than the dressed ones) are fixed,
the spin-one-half phase-square contributes gamma²/4 and the
orthogonal magnetic leakage contributes (1+gamma²)/2 to the second
derivative along each genuine corner difference. -/
theorem physical_hessian_scale (g phase leak:R)
 (ph:4*phase=g^2)(damp:2*leak=1+g^2):4*(phase+leak)=2+3*g^2:=by grind
/-- Linearized polar redefinition: each half-slot compact phase telescopes
into its incident link. The remaining face curl is the dressed one. -/
theorem dress_cycle (a b c d in₀ out₀ in₁ out₁ in₂ out₂ in₃ out₃ g:R):
 a+b+c+d+g*((out₀-in₀)+(out₁-in₁)+(out₂-in₂)+(out₃-in₃)) =
 (a+g*(out₀-in₁))+(b+g*(out₁-in₂))+
 (c+g*(out₂-in₃))+(d+g*(out₃-in₀)):=by grind
/-- Gaussian precision on a corner with the DRESSED compact links fixed:
removing the physically induced first-order phase leaves magnetic leakage.
Thus rescaled unconditioned boosts have component covariance
2/(1+gamma²) times the exact inverse graph matrix checked above. -/
theorem dressed_scale (g bare coherent leak:R)(raw:4*bare=2+3*g^2)
 (phase:4*coherent=g^2)(remove:leak=bare-coherent):4*leak=2*(1+g^2):=by grind
theorem finish_square (h y z k:R)(stationary:h=k*z):
 2*h*y-k*y^2=k*z^2-k*(y-z)^2:=by grind
#print axioms inverse
#print axioms measured_variance
#print axioms physical_hessian_scale
end LQG.Continuum.ConditionalRapidity
