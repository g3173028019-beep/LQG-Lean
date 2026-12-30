import LQG.Geometry.PairedVolumeSpectralReadout
import LQG.Geometry.JacobiShapeMetric
/-! Justification of the physical probabilities in the paired-spin
recoupling basis. The distinct measured 01 channels force orthogonality;
self-adjointness of the volume fixes every remaining diagonal norm ratio.
The calculation works over fields containing the rational coefficients. -/
namespace LQG.Geometry.PairedVolumeMetric
open Lean.Grind LQG.Geometry.VolumeEigenChannel LQG.Geometry.VolumeEigenWeights
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.HermitianSpinorCriterion
open LQG.Geometry.PairedVolumeTrace LQG.Geometry.PairedVolumeSpectralReadout
set_option maxHeartbeats 1400000
variable {R:Type} [Field R]

theorem diagonal_of_pair (E:Nat→R) (m:Nat) (G:Nat→Nat→R)
 (sep:∀i j,i≤m→j≤m→i≠j→E i≠E j)
 (pair:∀i j,i≤m→j≤m→E i*G i j=G i j*E j)
 (i j:Nat) (hi:i≤m) (hj:j≤m) (neq:i≠j) : G i j=0 := by
 have s:=sep i j hi hj neq;have p:=pair i j hi hj
 apply cancelF _ 0 (E i-E j) (by grind);grind

theorem uniquely_weighted (up dn d:Nat→R) (m:Nat) (nonzero:∀k,k<m→up k≠0)
 (balanced:∀k,k<m→up k*d (k+1)=dn k*d k) (k:Nat) (hk:k≤m) :
 d k=d 0*metric up dn k := by
 have rel (k:Nat) (hk:k≤m): prodE up k*d k=d 0*prodE dn k := by
   induction k with
   | zero=>simp [prodE] <;> grind
   | succ k ih=>
     calc prodE up (k+1)*d (k+1)=prodE up k*(up k*d (k+1)) := by simp only [prodE];grind
          _ = dn k*(prodE up k*d k) := by rw [balanced k (by omega)];grind
          _ = _ := by rw [ih (by omega)];simp only [prodE];grind
 have ne:=nzprefix up k (fun i hi=>nonzero i (by omega));have inv:=Field.mul_inv_cancel ne
 apply cancelF _ _ _ ne
 rw [rel k hk];unfold metric;rw [Field.div_eq_mul_inv];grind

/-- At a pair of adjacent labels all off-diagonal metric entries vanish
by the measured pair grasp. Writing <e_k,H e_(k+1)>=<H e_k,e_(k+1)>
therefore gives exactly the balanced condition below; setting it imposes
only operator self-adjointness, not an assumed angular probability. -/
theorem magnetic_norm (m p:Nat) (e:Inclusion Rat R) (G:Nat→Nat→R)
 (pair:∀i j,i≤m→j≤m→e.f (eig (m+p) i)*G i j=G i j*e.f (eig (m+p) j))
 (volume:∀k,k<m→e.f (u m p k)*G (k+1) (k+1)=e.f (v m p k)*G k k)
 (i j:Nat) (hi:i≤m) (hj:j≤m) :
 G i j=if i=j then G 0 0*metric (fun k=>e.f (u m p k)) (fun k=>e.f (v m p k)) i else 0 := by
 by_cases eq:i=j
 · subst j;rw [ite_eq_left rfl]
   apply uniquely_weighted _ _ (fun k=>G k k) _ _ volume _ hi
   intro k hk h;rw [←e.zero] at h
   have z:=e.injective h;have h:=((positive_hops m p k).1 hk);grind
 · rw [ite_eq_right eq];apply diagonal_of_pair _ m G _ pair i j hi hj eq
   intro k l hk hl ne h
   have ex:=e.injective h
   by_cases kl:k<l
   · have a:=LQG.Geometry.JacobiShapeMetric.eig_separated (m+p) k l kl;grind
   · have a:=LQG.Geometry.JacobiShapeMetric.eig_separated (m+p) l k (by omega);grind
#print axioms magnetic_norm
end LQG.Geometry.PairedVolumeMetric
