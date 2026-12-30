import LQG.Geometry.PhysicalPauliPermutations
/-! The *operator* square of the oriented three-spin-half grasp,
with spectators unrestricted. This fixes the absolute-value polynomial
used for the Rovelli–Smolin sum; it is not an expectation identity. -/
namespace LQG.Geometry.HalfTripleAbsolute
open Lean.Grind LQG.Geometry.PhysicalPauliPermutations
variable {R:Type} [CommRing R]
def pair13 (i:R) (f:State R):State R:=fun p=>
 act1 i .x (act3 i .x f) p+act1 i .y (act3 i .y f) p+act1 i .z (act3 i .z f) p
def pair23 (i:R) (f:State R):State R:=fun p=>
 act2 i .x (act3 i .x f) p+act2 i .y (act3 i .y f) p+act2 i .z (act3 i .z f) p
theorem pair13_swap (i:R) (hi:i*i= -1) (f:State R) (p:B3):
 pair13 i f p=2*f (p.2.2,p.2.1,p.1)-f p:=by
 rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> simp [pair13,act1,act3,pauli] <;> grind
theorem pair23_swap (i:R) (hi:i*i= -1) (f:State R) (p:B3):
 pair23 i f p=2*f (p.1,p.2.2,p.2.1)-f p:=by
 rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> simp [pair23,act2,act3,pauli] <;> grind
theorem square (i:R) (hi:i*i= -1) (f:State R) (p:B3):
 triple8 i (triple8 i f) p=6*f p-2*(pair4 i f p+pair13 i f p+pair23 i f p):=by
 simp only [triple_squared i hi,pair_physical i hi,pair13_swap i hi,pair23_swap i hi,cyc,ant,swap]
 rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> dsimp only <;> grind
theorem cube (i:R) (hi:i*i= -1) (f:State R) (p:B3):
 triple8 i (triple8 i (triple8 i f)) p=12*triple8 i f p:=by
 simp only [triple_squared i hi,triple_physical i hi,cyc,ant];grind
theorem square_scaled_idempotent (i:R) (hi:i*i= -1) (f:State R) (p:B3):
 triple8 i (triple8 i (triple8 i (triple8 i f))) p=12*triple8 i (triple8 i f) p:=cube i hi _ p
#print axioms cube
#print axioms square
end LQG.Geometry.HalfTripleAbsolute
