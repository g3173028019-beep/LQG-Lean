import LQG.Kinematics.AnalyticMeshManifoldSolePuncture
import LQG.Kinematics.PolymerWilsonAllSpinCost
/-! Physical area eigenvalue of the separating disk, with the spin
Casimir, not just an integer indicator. Units: 8π|γ|ℓ_P² = 1; spin
n is twice the usual j. Magnetic directions and the vertex contraction
can be arbitrary because the puncture is in an open edge. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
theorem physical_root (complete:orderComplete R)(n:Nat):
 ∃q:R,0≤q ∧ 4*q*q=num R n*(num R n+2):=by
 cases n with
 | zero=>exact ⟨0,by grind,by dsimp [num];grind⟩
 | succ n=>
   have z:=num_nn (R:=R) n
   have p:0<num R (n+1):=by dsimp [num];grind
   have j:=OrderedRing.mul_pos p (show 0<num R (n+1)+2 by grind)
   obtain ⟨y,yp,yy⟩:=field_pos_root complete _ j
   have inv2:(2:R)*2⁻¹=1:=Field.mul_inv_cancel (by grind)
   have pos2:0<(2:R)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   exact ⟨y*2⁻¹,by have m:=OrderedRing.mul_pos yp pos2;grind,by grind⟩
def casimirArea (complete:orderComplete R):PositiveSpectrum R where
 a n:=Classical.choose (physical_root complete n)
 nn n:=(Classical.choose_spec (physical_root complete n)).1
 eigen n:=(Classical.choose_spec (physical_root complete n)).2
theorem half_gap_pos (w:PositiveSpectrum R):0<w.a 1:=by
 have s:=(first_costs w).1;have nn:=w.nn 1;by_cases z:w.a 1=0;grind;grind
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
def Disk.punctureArea (d:Disk a t)(w:PositiveSpectrum R)(j:(P→Prop)→Nat):R:=
 ((((basisOf D).filter (fun b=>decide (d.hits b))).map Cell.key).map (fun e=>w.a (j e))).foldr (fun x y=>x+y) 0
theorem Disk.eigenvalue (ops:HoodOps S)(d:Disk a t)(inside:openRange a.atom.lo a.atom.hi t)
 (w:PositiveSpectrum R)(j:(P→Prop)→Nat):d.punctureArea w j=w.a (j a.key):=by
 dsimp only [punctureArea];rw [d.sole_puncture ops inside];simp;grind
theorem Disk.spin_detected (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)
 (inside:openRange a.atom.lo a.atom.hi t)(j:(P→Prop)→Nat)(colored:j a.key≠0):
 let w:=casimirArea complete
 0<w.a 1 ∧ w.a 1≤d.punctureArea w j ∧ 
 4*d.punctureArea w j*d.punctureArea w j=num R (j a.key)*(num R (j a.key)+2):=by
 dsimp only;rw [d.eigenvalue ops inside]
 exact ⟨half_gap_pos _,ordered _ _ _ (by omega),(casimirArea complete).eigen _⟩
#print axioms Disk.spin_detected
end LQG.Kinematics.AnalyticMesh.AtlasGeom

