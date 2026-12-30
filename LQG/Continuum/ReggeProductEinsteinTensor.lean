import LQG.Continuum.ReggeNariaiStationary
/-! Weak Einstein tensor on a product of two polyhedral two-surfaces.
At a conical hinge, the curvature is supported in the orthogonal
two-plane and weighted by the true angle deficit times hinge area.
Take the full Ricci and trace contractions by four indices, including
mixed directions. In each factor's block the Einstein tensor sees
the OTHER surface's Gaussian curvature. Thus vanishing of the scalar
residual alone is not a vacuum test. These formulas apply to the
angular observation rectangles of the inscribed latitude mesh. -/
namespace LQG.Continuum.ProductRegge
open Std Lean.Grind
def inFirst (i:Fin 4):Bool:=decide (i.val<2)
def tensorA (i k j l:Fin 4):Int:=if inFirst i then Riem i k j l else 0
def tensorB (i k j l:Fin 4):Int:=if inFirst i then 0 else Riem i k j l
def contract (P:Fin 4→Fin 4→Fin 4→Fin 4→Int)(i j:Fin 4):Int:=
 ((List.finRange 4).map fun k=>P i k j k).sum
def contraction2 (P:Fin 4→Fin 4→Fin 4→Fin 4→Int):Int:=
 ((List.finRange 4).map fun i=>contract P i i).sum
def coeff (P:Fin 4→Fin 4→Fin 4→Fin 4→Int)(i j:Fin 4):Int:=
 2*contract P i j-contraction2 P*kron i j
theorem both_trace:contraction2 tensorA=2 ∧ contraction2 tensorB=2:=by decide +kernel
theorem complete_tensor (i j:Fin 4):coeff tensorA i j=(if inFirst i then 0 else -2*kron i j) ∧
 coeff tensorB i j=(if inFirst i then -2*kron i j else 0):=by revert i j;decide +kernel

variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast
/-- A,B are volumes of the two observed slope/longitude regions,
k,g are their integrated Gaussian curvatures. Deficits on one factor
are paired with actual areas on the other. We give twice the
densitized (G+Λg), avoiding fractions in the ring. -/
def observable (i j:Fin 4)(lam A B k g:R):R:=
 (coeff tensorA i j:R)*(k*B)+(coeff tensorB i j:R)*(A*g)+
 2*(kron i j:R)*lam*(A*B)
theorem block_law (i j:Fin 4)(lam A B k g:R):
 observable i j lam A B k g=
 if inFirst i then 2*(kron i j:R)*A*(lam*B-g)
 else 2*(kron i j:R)*B*(lam*A-k):=by
 obtain ⟨e,f⟩:=complete_tensor i j
 rw [observable,e,f];cases h:inFirst i <;> simp only [Bool.false_eq_true,
  ite_false,ite_true,Ring.intCast_zero,Ring.intCast_mul,Ring.intCast_neg] <;> grind

theorem vacuum_tensor (lam A B k g:R)(a:lam*A=k)(b:lam*B=g)(i j:Fin 4):
 observable i j lam A B k g=0:=by rw [block_law,a,b];split <;> grind
/-- Nonzero anisotropic residual even when the scalar equation holds.
For unit sampled areas and Λ=2, K₁=1, K₂=3 give opposite diagonal
residuals. The certified off-diagonal entries are genuinely zero. -/
theorem false_scalar_only:
 ((List.finRange 4).map fun i=>observable i i (2:Int) 1 1 1 3).sum=0 ∧
 observable 0 0 (2:Int) 1 1 1 3= -2 ∧ observable 3 3 (2:Int) 1 1 1 3=2:=by decide +kernel
#print axioms complete_tensor
#print axioms block_law
#print axioms vacuum_tensor
end LQG.Continuum.ProductRegge
