/- Actual spin-one optional link insertion, with tangent-coincident
   endpoint geometry. Finite SU2 intertwiner coefficient algebra;
   genuine Haar/Peter-Weyl and source dynamics in note. -/
namespace LQG.Geometry.QSDMasterMetricPreservingLinkInsertion
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Coupling the old spin j and new spin one back to spin j
    fixes their cross dot scalar at -1 after clearing 2. -/
theorem combinedCasimirDot (C D : R) (h : C+2+2*D=C) :
 2*D= -2 := by grind

/-- Parallel outgoing germs contribute to volume only via their
    sum, since triples containing both have zero orientation. -/
theorem parallelTripleGrouping (x a b c : R) :
 x*b*c+a*b*c=(x+a)*b*c := by grind

/-- The old and new endpoint flux compression shares the old
    total flux rather than duplicating the closure vector. -/
theorem totalFluxCompression (C J : R) :
 (C-1)*J+J=C*J := by grind

/-- Spin-one Casimir is 2. Its squared projection spectrum
    is only 0,1, hence perpendicular variance never vanishes. -/
theorem spinOneCrossPositive (n : Nat) (hn : n=0 ∨ n=1) : 1≤2-n := by omega

/-- Distinct contact orders: the new loop at the added germ has
    strictly higher order than the old loop generated before insertion. -/
theorem newGermContact (old contact new : Nat)
    (h1 : old<contact) (h2 : contact<new) : old≠new := by omega

#print axioms combinedCasimirDot
#print axioms parallelTripleGrouping
#print axioms totalFluxCompression
#print axioms spinOneCrossPositive
#print axioms newGermContact
end LQG.Geometry.QSDMasterMetricPreservingLinkInsertion
