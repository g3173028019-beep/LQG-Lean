import LQG.Kinematics.ALGenusTwoDehnTwist
import LQG.Kinematics.ALIntrinsicWilsonCenterFlip
/-! True open and closed temporal plaquette words of a cubical BF
cylinder. When the intermediate spatial faces are not reapplied,
the two temporal words convolve by a genuine group product. Closing
the strip gives a word conjugate to the inverse cubical commutator.
The trace with a marked colour must take the vertex magnetic character;
a half-integral line changes sign under a lift of the temporal handle,
whereas the trivial and nontrivial integer colours survive in the trace. -/
namespace LQG.Kinematics.CubicalCylinder
open LQG.Kinematics.ClosedCarrier
open LQG.Kinematics.GenusTwoSeam (handle)
open LQG.Kinematics.GenusTwoTwist (conj)
section G
variable {G:Type}[One G][Mul G][Inv G][Laws G]
def strip (q g h:G):G:=h⁻¹*conj q g
theorem glue_words (p q g h k:G):
 strip q h k*conj q (strip p g h)=strip (q*p) g k:=by
 simp only [strip,conj,inv_mul,Laws.assoc,inv_left,inv_right]
theorem closed (q g:G):strip q g g=conj g⁻¹ (handle g q)⁻¹:=by
 simp only [strip,conj,handle,inv_mul,inv_inv,Laws.assoc,Laws.inverseL,Laws.unitR]
end G
open Lean.Grind
open LQG.Kinematics.RadialPulse (chi)
open LQG.Kinematics.RelationalWilson (phase center)
variable {R:Type}[CommRing R]
theorem even_odd (k:Nat):phase R (2*k)=1 ∧ phase R (2*k+1)= -1:=by
 induction k with
 | zero=>dsimp [phase];grind
 | succ k ih=>
   have e:2*(k+1)=2*k+2:=by omega
   rw [e];simp only [phase];grind [phase]
theorem center_orbit_trace (a:R)(k:Nat):
 chi (-a) (2*k)+chi a (2*k)=2*chi a (2*k) ∧
 chi (-a) (2*k+1)+chi a (2*k+1)=0:=by
 rw [center,center]
 have h:=even_odd (R:=R) k
 grind
def dim:Nat→R | 0=>1 | n+1=>dim n+1
theorem central_dimension (k:Nat):chi (2:R) k=dim k:=by
 match k with
 | 0=>dsimp [chi,dim]
 | 1=>dsimp [chi,dim];grind
 | k+2=>
  rw [chi,central_dimension k,central_dimension (k+1)]
  simp only [dim];grind
theorem closed_colour (k:Nat):
 chi (2:R) (2*k)=dim (2*k) ∧ chi (-2:R) (2*k)=dim (2*k):=by
 have e:chi (-(2:R)) (2*k)=phase R (2*k)*chi 2 (2*k):=center 2 _
 rw [e,central_dimension,(even_odd k).1];grind
#print axioms glue_words
#print axioms closed
#print axioms center_orbit_trace
#print axioms closed_colour
end LQG.Kinematics.CubicalCylinder
