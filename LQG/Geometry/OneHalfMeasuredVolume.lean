import LQG.Geometry.OneHalfHeronReadout
/-! A full physical matrix action, not a conditional eigenvalue: in
each total spin sector the SQUARE of the signed 4q from measured
magnetic hopping columns is scalar on the complete cut space. -/
namespace LQG.Geometry.OneHalfMeasuredVolume
open Lean.Grind Std LQG.Geometry.OneHalfHeronReadout LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.UnequalMagneticVolumeGap (upv dnv)
open LQG.Geometry.VolumeEigenChannel (large)
open LQG.Geometry.SchwingerShapeReduction
def trim {R:Type} [OfNat R 0] (m:Nat) (f:Nat→R) (k:Nat):R:=if k≤m then f k else 0
def act (m:Spins) (f:Nat→Rat):Nat→Rat:=trim (rankDegree m) (large (upv m) (dnv m) (trim (rankDegree m) f))
theorem squared (a b t n:Nat) (adm:admissible (labels a b t) n) (f:Nat→Rat) (k:Nat) (hk:k≤rankDegree (labels a b t)):
 act (labels a b t) (act (labels a b t) f) k=T a b t*f k:=by
 let m:=labels a b t
 rcases actual_link a b t n adm with ⟨r,z⟩|⟨r,z⟩
 · have e:k=0:=by omega
   subst k;simp only [act,r,trim,large,z] <;> simp <;> grind
 · have e:k=0 ∨ k=1:=by omega
   rcases e with e|e <;> subst k <;> simp only [act,r,trim,large] <;> simp <;> grind
#print axioms squared
end LQG.Geometry.OneHalfMeasuredVolume
