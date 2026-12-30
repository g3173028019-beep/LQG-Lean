import LQG.Geometry.CutBondCrossings
/-! Disjoint and overlapping local pair products, necessary for the true
second moment of high-valence sums. Disjoint antisymmetrizers delete two
pairs exactly; overlapping ones do not factorize. -/
namespace LQG.Geometry.PairPairMagneticMoment
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.GeneralSpinorGaussNorm LQG.Geometry.FluxMatchingMarginal
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast

def swap13 (f:State R) : State R := fun p=>f (p.2.2,p.2.1,p.1)
def swap23 (f:State R) : State R := fun p=>f (p.1,p.2.2,p.2.1)
def p12 (f:State R) : State R := fun p=>f p-swap f p
def p13 (f:State R) : State R := fun p=>f p-swap13 f p
def p23 (f:State R) : State R := fun p=>f p-swap23 f p

/-- Each p is twice the orthogonal pair-singlet projector. The simple
anticommutator identity uses local dimension two and would be WRONG for
three fundamentals of local dimension ≥3. -/
theorem shared_slot (f:State R) (p:B3) :
    p12 (p13 f) p+p13 (p12 f) p=p12 f p+p13 f p-p23 f p := by
  rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;>
    simp [p12,p13,p23,swap,swap13,swap23] <;> grind

theorem same_pair (f:State R) (p:B3) : p12 (p12 f) p=2*p12 f p := by
  simp [p12,swap];grind

def four (n:Nat) (t:List (Site R)) (u v w x a b c d:Spinor R) :=
  two n (tensor w c::tensor x d::t) u v a b

/-- Exactly four times the unnormalized joint pair-singlet reading on an
arbitrary coherent packet (four selected constituents, all spectators).
At hermitian specialization the RHS has the weight of matchings containing
both marked edges. At total 2N legs its prefactor is therefore N(N+1). -/
theorem double_delete (n:Nat) (t:List (Site R)) (u v w x a b c d:Spinor R) :
    four (n+2) t u v w x a b c d-four (n+2) t u v w x b a c d-
    four (n+2) t u v w x a b d c+four (n+2) t u v w x b a d c=
    ((n+3:Int):R)*((n+2:Int):R)*
    (bracket u v*bracket a b)*(bracket w x*bracket c d)*magneticElement n [] t := by
  have h1:=unnormalized (n+1) (tensor w c::tensor x d::t) u v a b
  have h2:=unnormalized (n+1) (tensor w d::tensor x c::t) u v a b
  have h3:=unnormalized n t w x c d
  unfold four;unfold two at h3;grind

#print axioms shared_slot
#print axioms same_pair
#print axioms double_delete
end LQG.Geometry.PairPairMagneticMoment
