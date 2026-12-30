/- True fixed-color geometry coherence witness with imperfect pair
   matching: finite phase characters and positive determinant threshold. -/
namespace LQG.Geometry.QSDMasterTransportImperfectMatch
open Lean.Grind

/-- Phase frequencies of a two-level pair measurement are -1,0,1.
    A three-phase grid distinguishes them without aliasing. -/
theorem threePhaseNoAlias (a b : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (h : (a-b)%3=0) : a=b := by omega

variable {R:Type} [CommRing R]
/-- Determinant of the partial transpose's tested 2x2 block,
    written with the real/imaginary parts of the coherence. -/
theorem pptMinor (p q x y : R) :
 p*q-(x*x+y*y)=p*q-x*x-y*y := by grind

/-- With exact matching the two unwanted diagonal weights vanish. -/
theorem exactMatchMinor (x y : R) :
 (0:R)*0-(x*x+y*y)= -(x*x+y*y) := by grind

#print axioms threePhaseNoAlias
#print axioms pptMinor
#print axioms exactMatchMinor
end LQG.Geometry.QSDMasterTransportImperfectMatch
