import LQG.Kinematics.AnalyticMeshActualPulseChart
import LQG.Kinematics.AnalyticMeshCoarseHaar
/-! Nonabelian conditional replacement: averaging actual injected group
elements (not squares of Haar samples) removes every correlation of the
target coarse link with all unacted data. This assumes no original Haar
law and no independence of the two half transports. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R V Ω B:Type} [Field R]
structure TestHaar (R V:Type) [Field R] extends HaarDomain R V where
 flipTests:∀f,admissible f→admissible (fun q=>f q⁻¹)
theorem TestHaar.rightShift (M:TestHaar R V)(F:Spin R→V)(ok:M.admissible F)(r:Spin R):
 M.admissible (fun x=>F (x*r)) ∧ M.I (fun x=>F (x*r))=M.I F:=by
 let G:=fun x:Spin R=>F x⁻¹
 let C:=fun x:Spin R=>G (r⁻¹*x)
 have goodG:M.admissible G:=M.flipTests F ok
 have goodC:M.admissible C:=M.leftTests G goodG r⁻¹
 have back:(fun x=>C x⁻¹)=(fun x=>F (x*r)):=by funext x;simp only [C,G,inv_mul,inv_inv]
 rw [←back]
 exact ⟨M.flipTests C goodC,(M.reverse C goodC).trans ((M.left G goodG r⁻¹).trans (M.reverse F ok))⟩
theorem TestHaar.sandwich (M:TestHaar R V)(F:Spin R→V)(ok:M.admissible F)(L U:Spin R):
 M.I (fun q=>F (L*q*U))=M.I F:=by
 have h:=M.rightShift F ok U
 exact (M.left (fun q=>F (q*U)) h.1 L).trans h.2
theorem private_conditional (M:TestHaar R V)(E:(Ω→V)→V)(L U:Ω→Spin R)(others:Ω→B)(F:Spin R→B→V)
 (ok:∀v,M.admissible (fun q=>F q (others v)))
 (invariance:∀q,E (fun v=>F (L v*q*U v) (others v))=E (fun v=>F (L v*U v) (others v)))
 (fubini:M.I (fun q=>E (fun v=>F (L v*q*U v) (others v)))=E (fun v=>M.I (fun q=>F (L v*q*U v) (others v)))):
 E (fun v=>F (L v*U v) (others v))=E (fun v=>M.I (fun q=>F q (others v))):=by
 calc
  E (fun v=>F (L v*U v) (others v))=M.I (fun _=>E (fun v=>F (L v*U v) (others v))):=(M.constant _).symm
  _=M.I (fun q=>E (fun v=>F (L v*q*U v) (others v))):=congrArg M.I (funext (fun q=>(invariance q).symm))
  _=E (fun v=>M.I (fun q=>F (L v*q*U v) (others v))):=fubini
  _=E (fun v=>M.I (fun q=>F q (others v))):=congrArg E (funext (fun v=>M.sandwich _ (ok v) _ _))
#print axioms private_conditional
end LQG.Kinematics.AnalyticMesh
