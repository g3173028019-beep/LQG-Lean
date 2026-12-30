import LQG.Geometry.SingletEdgeDeletion
import LQG.Geometry.HermitianSpinorCriterion
/-! Exact bond marginal identity. If H is the full Hermitian matching
sum and B*Hrest the total positive weight of all matchings containing a
specific edge, then the projected half-spin singlet probability on that
pair is (n+2)/2 times B*Hrest/H at 2n+2 constituents. This turns a
physical flux correlation into a genuine random-matching observable. -/
namespace LQG.Geometry.FluxMatchingMarginal
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector LQG.Geometry.AllHalfMatchingResolution
open LQG.Geometry.GeneralSpinorGaussNorm LQG.Geometry.GeneralGeometricMoments
open LQG.Geometry.SingletEdgeDeletion LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.ProjectedLocalReadout LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.HermitianSpinorCriterion LQG.Geometry.CoherentGaussSupport
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast
def two (n:Nat) (ds:List (Site R)) (u v a b:Spinor R) :=
  magneticElement n [] (tensor u a::tensor v b::ds)

theorem unnormalized (n:Nat) (ds:List (Site R)) (u v a b:Spinor R) :
    two (n+1) ds u v a b - two (n+1) ds u v b a =
      ((n+2:Int):R)*bracket u v*bracket a b*magneticElement n [] ds := by
  let k:=fun (i j l m:Bool)=>magneticElement (n+1) [(i,l),(j,m)] ds
  let d:=((n+2:Int):R)*magneticElement n [] ds
  have h00:k false false false true=k false false true false := by
    have h:=spectator_delete n false false false true [] ds
    simp only [eps] at h;dsimp [k];grind
  have h01:k false true false true=k false true true false+d := by
    have h:=spectator_delete n false true false true [] ds
    simp [eps] at h;dsimp [k,d];grind
  have h10:k true false false true=k true false true false-d := by
    have h:=spectator_delete n true false false true [] ds
    simp [eps] at h;dsimp [k,d];grind
  have h11:k true true false true=k true true true false := by
    have h:=spectator_delete n true true false true [] ds
    simp [eps] at h;dsimp [k];grind
  unfold two
  simp only [magneticElement,tensor,List.nil_append,List.cons_append,bracket]
  dsimp [k,d] at h00 h01 h10 h11
  rw [h00,h01,h10,h11]
  grind

/-- Use the actual physical Pauli pair, not just a formal swap. The
bracket insertion has exactly the positive matching weight when ket=bra†.
The free third slot is arbitrary and belongs to the remaining packet. -/
theorem physical_flux (n:Nat) (ds:List (Site R)) (u v w a b c:Spinor R) (i:R) (hi:i*i= -1) :
    read3 (n+1) ds u v w (pair4 i (wave a b c))=
      amp (n+1) ds u v w a b c-
      2*((n+2:Int):R)*bracket u v*bracket a b*magneticElement n [] (tensor w c::ds) := by
  rw [pair_first _ _ _ _ _ _ _ _ _ hi]
  have h:=unnormalized n (tensor w c::ds) u v a b
  unfold two at h;unfold amp;grind

variable {C:Type} [CommRing C]
/-- In Hermitian coordinates there is no phase in the deleted-edge weight;
the corresponding normalized edge marginal is its value divided by H. -/
theorem hermitian_deleted (e:Inclusion R C) (i:C) (hi:i*i= -1)
    (n:Nat) (s:List (CSpin R)) (u v:CSpin R) :
    two (n+1) (polarizedSites e i s) (decode e (-i) u) (decode e (-i) v) (decode e i u) (decode e i v)-
    two (n+1) (polarizedSites e i s) (decode e (-i) u) (decode e (-i) v) (decode e i v) (decode e i u)=
      ((n+2:Int):C)*e.f (bracketNorm u v*haf bracketNorm n s) := by
  rw [unnormalized,complex_norm _ _ hi,e.mul,←squared_bracket e i hi];grind

#print axioms unnormalized
#print axioms physical_flux
#print axioms hermitian_deleted
end LQG.Geometry.FluxMatchingMarginal
