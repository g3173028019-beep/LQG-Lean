import LQG.Canonical.MasterQSDDressedArc
namespace LQG.Canonical.MasterQSDValenceSeed
open LQG.Canonical.MasterQSDDressedArc
open Lean.Grind Std
def g3 (x : U) : U := ⟨x.b-x.c,-2352*x.a-2328*x.b-4752*x.c,2352*x.a+4752*x.b+2328*x.c,-2328*x.b+2328*x.c⟩
def g4 (x : U) : U := ⟨0,-2328*x.c+2328*x.d,2328*x.b-2328*x.d,-2328*x.b+2328*x.c⟩
def hi1 (x : U) : U := ⟨25*x.a,-24*x.a-24*x.c-24*x.d,25*x.c,25*x.d⟩
def hi2 (x : U) : U := ⟨x.a+x.c,25*x.b,24*x.a+24*x.c,25*x.d⟩
def z := hi2 (hi1 (sub (B g3 init) (sc 230496 init)))
theorem marker : B g3 (B g3 init) = sc 17166624 (B g3 init) ∧ sing2 (B g3 init) = 460992 ∧ g4 init = ⟨0,0,0,0⟩ ∧ z = ⟨136886400,3285273600,3285273600,-6844320000⟩ := by decide +kernel
theorem affine_neighbor {F : Type} [Field F] (a b t : F) (h0 : a+t*b=0) (h1 : a+(t+1)*b=0) : a=0 := by grind
theorem valence_denominator (m : Nat) : 4*((m+4)*(m+3)*(m+2)) = (m+4)^3 + (m+4)*(3*m^2+12*m+8) := by grind
#print axioms marker
#print axioms affine_neighbor
#print axioms valence_denominator
end LQG.Canonical.MasterQSDValenceSeed
