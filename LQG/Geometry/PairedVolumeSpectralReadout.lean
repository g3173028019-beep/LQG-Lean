import LQG.Geometry.VolumeEigenWeights
import LQG.Geometry.PairedVolumeTrace
import LQG.Geometry.HermitianSpinorCriterion
/-! Exact finite orientation spectrum and channel-by-channel eigenstate
readouts of a real four-face (j,j,l,l) node. The spectral root may be
irrational: the theorem ranges over any ordered field containing its
rational magnetic coefficients. -/
namespace LQG.Geometry.PairedVolumeSpectralReadout
open Lean.Grind Std LQG.Geometry.PairedVolumeColumns LQG.Geometry.PairedVolumeTrace
open LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.VolumeSpectralPolynomials
open LQG.Geometry.VolumeEigenChannel LQG.Geometry.VolumeEigenWeights
open LQG.Geometry.HermitianSpinorCriterion
set_option maxHeartbeats 1800000
variable {R:Type} [Field R]

def minus (up dn f:Nat→R) : Nat→R
 | 0=> -dn 0*f 1 | k+1=>up k*f k-dn (k+1)*f (k+2)
theorem actual_chart (m p:Nat) (f:Nat→Rat) (k:Nat) :
 minus (u m p) (v m p) f k=act m p f k := by cases k <;> rfl

/-- 4Q=−iK. Exact phase conjugation before diagonalization. -/
theorem conjugate (i:R) (hi:i^2= -1) (up dn f:Nat→R) (k:Nat) :
 -i*minus up dn (fun k=>(-i)^k*f k) k=(-i)^k*large up dn f k := by
 cases k with
 | zero=>simp [minus,large] <;> grind
 | succ k=>simp only [minus,large,Semiring.pow_succ];grind

theorem positive_hops (m p k:Nat) :
 (k<m→0<u m p k) ∧ 0<v m p k := by
 have q:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have a:=OrderedRing.natCast_nonneg (R:=Rat) (a:=m)
 have b:=OrderedRing.natCast_nonneg (R:=Rat) (a:=p)
 have s:0<(k:Rat)+1:=by grind
 have ss:=OrderedRing.mul_pos s s
 have y:wt (k+1)*v m p k=low m ((m:Rat)+p) ((k:Rat)+1):=divide _ _ (wtNz _)
 have t:=OrderedRing.mul_pos (OrderedRing.mul_pos ss (show 0<(m:Rat)+((k:Rat)+1)+1 by grind))
       (show 0<((m:Rat)+p)+((k:Rat)+1)+1 by grind)
 have pv:0<wt (k+1)*v m p k:=by rw [y];unfold low;grind
 have vd:=OrderedRing.mul_pos_iff.mp pv;have w:=wtPos (k+1)
 refine ⟨?_,by grind⟩;intro hk
 have r:=Rat.natCast_lt_natCast.mpr hk
 have b1:0<(m:Rat)-k:=by grind
 have b2:0<(m:Rat)+p-k:=by grind
 have val:=OrderedRing.mul_pos (OrderedRing.mul_pos ss b1) b2
 have s:wt k*u m p k=high m ((m:Rat)+p) k:=divide _ _ (wtNz _)
 have pu:0<wt k*u m p k:=by rw [s];unfold high;grind
 have ud:=OrderedRing.mul_pos_iff.mp pu;have w:=wtPos k;grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- The single monic polynomial with L_s = s⁴((m+1)²−s²)
((m+p+1)²−s²)/(4s²−1) gives all signed eigenvalues x=4Q. At each
root its derivative is nonzero; every intermediate-spin weight follows
from the actual eigenvector, with normalization fixed by that derivative. -/
theorem measured_spectrum (m p:Nat) (e:Inclusion Rat R) (positive:∀q:Rat,0<q→0<e.f q) (x:R) :
 let up:=fun k=>e.f (u m p k);let dn:=fun k=>e.f (v m p k);let L:=bond up dn
 ((∃f:Nat→R,eigen m up dn x f ∧ ∃k,k≤m ∧ f k≠0) ↔ poly L x (m+1)=0) ∧
 (poly L x (m+1)=0→slope L x (m+1)≠0 ∧
  bondProd up dn m*total up dn x m=slope L x (m+1)*poly L x m ∧
  ∀k,k≤m→bondProd up dn k*weight up dn x k=(poly L x k)^2) := by
 let up:=fun k=>e.f (u m p k);let dn:=fun k=>e.f (v m p k)
 have a (k:Nat) (hk:k<m):0<up k:=positive _ ((positive_hops m p k).1 hk)
 have b (k:Nat):0<dn k:=positive _ (positive_hops m p k).2
 constructor
 · exact exact_spectrum m up dn x (fun k _=>by have z:=b k;grind)
 · intro root;have sr:=simple (R:=R) (bond up dn) x m (fun k hk=>OrderedRing.mul_pos (a k hk) (b k)) root
   refine ⟨sr.2.1,(intensity up dn x m a (fun k _=>b k) root).1,?_⟩
   intro k hk;apply coordinate
   · intro i hi;have z:=a i (by omega);grind
   · intro i hi;have z:=b i;grind
#print axioms conjugate
#print axioms measured_spectrum
end LQG.Geometry.PairedVolumeSpectralReadout
