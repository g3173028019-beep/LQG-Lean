import LQG.Geometry.CubicHalfTangentResolution
import LQG.Geometry.CubicHalfPacket
/-! At fixed internal octahedral spinor labels, changing one embedded
tangent changes the AL readout but not the Gauss projection. These moments
use the physical Gram, not Euclidean coordinates in the singlet basis. -/
namespace LQG.Geometry.CubicHalfTiltedPacket
open LQG.Geometry.CubicHalfGauss LQG.Geometry.CubicHalfPacket
open LQG.Geometry.CubicHalfTangentResolution
abbrev C5 := Fin 5→ZI
def packet : C5 := fun i => match i.val with
  | 0 => ⟨0,24⟩
  | 4 => ⟨-4,0⟩
  | _ => ⟨0,0⟩
def fromC (v:C5) (p:Nat) : ZI :=
  sumZ (List.range 5) (fun a=>if h:a<5 then scl (channel a p) (v ⟨a,h⟩) else zero)
theorem same_packet (p:Nat) : fromC packet p=psi48 p := by
  ext <;> simp [fromC,packet,sumZ,sumI,List.range_succ,scl,channel,psi48] <;> omega

/-- Multiplication by i and the embedded real K matrix give 8Q. -/
def act8 (v:C5) : C5 := fun i => ⟨-tiltBlock (fun a=>(v a).im) i,tiltBlock (fun a=>(v a).re) i⟩
def gramC (v w:C5) : ZI := sumZ (List.range 5) (fun a=>
  if h:a<5 then scl (norm2 a) (times (bar (v ⟨a,h⟩)) (w ⟨a,h⟩)) else zero)
def m0 := (gramC packet packet).re
def m1 := (gramC packet (act8 packet)).re
def m2 := (gramC (act8 packet) (act8 packet)).re
def m4 := (gramC (act8 (act8 packet)) (act8 (act8 packet))).re
/-- Norm is 5376 in the fixed 48× conventions. E[Q] stays 12/7 while
E[Q²] becomes 51/7, and E[Q⁴] becomes 387/7. -/
theorem actual_moments :
    m0=5376 ∧ 7*m1=12*(8*m0) ∧ 7*m2=51*(8^2*m0) ∧ 7*m4=387*(8^4*m0) := by decide
/-- Variances in the tilted chamber: Var(Q)=213/49,
Var(Q²)=108/49. Thus positive AL volume is no longer sharp in the
same Gauss packet even though the cubic expectation of the orientation
itself did not change. -/
theorem signed_and_unsigned_variance :
    49*(m2*m0-m1^2)=213*(8^2*m0^2) ∧
    49*(m4*m0-m2^2)=108*(8^4*m0^2) ∧ 0<m4*m0-m2^2 := by decide
#print axioms same_packet
#print axioms actual_moments
#print axioms signed_and_unsigned_variance
end LQG.Geometry.CubicHalfTiltedPacket
