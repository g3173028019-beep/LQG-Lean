import LQG.Geometry.PairedContinuantBudget
import LQG.Geometry.JacobiLowEnergyBarrier
import LQG.Geometry.PairedVolumeSpectralReadout
/-! A uniform lower bound on the NONZERO spectrum of the true signed
four-face volume grasp. Applies to both parities and arbitrarily unequal
paired spins: no assumption on an already computed eigenvalue or inverse. -/
namespace LQG.Geometry.PairedPhysicalGap
open Lean.Grind Std
open LQG.Geometry.PairedVolumeTrace LQG.Geometry.PairedInverseTransfer
open LQG.Geometry.PairedInverseBudget LQG.Geometry.PairedContinuantBudget
open LQG.Geometry.HermitianSpinorCriterion LQG.Geometry.JacobiLowEnergyBarrier
open LQG.Geometry.VolumeSpectralPolynomials LQG.Geometry.VolumeEigenChannel
open LQG.Geometry.PairedVolumeSpectralReadout
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem inc_sixteen (e:Inclusion Rat R):e.f 16=(16:R) := by
 have h2:e.f 2=2:=by rw [show (2:Rat)=1+1 by grind,e.add,e.one];grind
 have h4:e.f 4=4:=by rw [show (4:Rat)=2+2 by grind,e.add,h2];grind
 have h8:e.f 8=8:=by rw [show (8:Rat)=4+4 by grind,e.add,h4];grind
 rw [show (16:Rat)=8+8 by grind,e.add,h8];grind

theorem monotone (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q) (a b:Rat) (h:a≤b):e.f a≤e.f b := by
 by_cases H:a=b
 · rw [H];grind
 · have z:=pos (b-a) (by grind);rw [inc_sub] at z;grind

theorem nonnegative_square (x:R):0≤x^2 := by
 by_cases h:0≤x
 · have z:=OrderedRing.mul_nonneg h h;grind
 · have z:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind

theorem nonzero_product (a b:R) (u:a≠0) (v:b≠0):a*b≠0 := by
 intro h;apply v;exact cancelF b 0 a u (by grind)

theorem root_budget (m p:Nat) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q)
 (x:R) (nz:x≠0) (root:poly (fun k=>e.f (ell m p k)) x (m+1)=0) :
 1≤x^2*e.f (LQG.Geometry.PairedInverseBudget.total m p) := by
 apply Classical.byContradiction;intro no
 let d:=count m;let L:=fun k=>e.f (ell m p k)
 let w:=fun k=>e.f (row m p k);let B:=fun k=>e.f (partialBudget m p k)
 have ho (i:Nat) (h:i<d):0<L (2*i+1):=pos _ (positive_link m p _ (by omega) (by dsimp [d,count] at h;omega))
 have he (i:Nat) (h:i<d):0≤L (2*i+2):=by
   by_cases H:2*i+2≤m
   · exact Std.le_of_lt (pos _ (positive_link m p _ (by omega) H))
   · have eq:2*i+2=m+1:=by dsimp [d,count] at h;omega
     dsimp [L];rw [eq,(endpoint m p).2,e.zero];grind
 have z:B 0=0:=e.zero
 have st (i:Nat) (_:i<d):B (i+1)=B i+w i:=e.add _ _
 have f (h:0<d):L 1*w 0=1:=by
   rw [show L 1*w 0=e.f (ell m p 1*row m p 0) from (e.mul _ _).symm,first m p (by dsimp [d,count] at h;omega),e.one]
 have nx (i:Nat) (h:i+1<d):L (2*(i+1)+1)*w (i+1)=1+L (2*i+2)*w i := by
   have eq:=congrArg e.f (row_recur m p i (by dsimp [d,count] at h;omega))
   simpa only [e.add,e.mul,e.one,L,w] using eq
 have x2:=nonnegative_square x
 have sm (i:Nat) (h:i≤d):0<1-x^2*B i := by
   have h0:=monotone e pos _ _ (prefix_le m p i h)
   change B i≤e.f (LQG.Geometry.PairedInverseBudget.total m p) at h0
   have y:=OrderedRing.mul_nonneg x2 (show 0≤e.f (LQG.Geometry.PairedInverseBudget.total m p)-B i by grind);grind
 have H:=barrier L w B x d ho he z st f nx sm d (by omega)
 have ne (i:Nat) (h:i<d):L (2*i+1)≠0:=by have y:=ho i h;grind
 have k:=continuants L x d ne;have s:=scale_ne L d ne
 have ae:(position L x d).1≠0:=by have y:=H.2.2.1;grind
 have be:(position L x d).2≠0:=by have y:=H.2.2.2.1;grind
 change poly L x (m+1)=0 at root
 by_cases q:m+1=2*d
 · rw [q,k.1] at root;exact nonzero_product _ _ s ae root
 · have r:m+1=2*d+1:=by dsimp [d,count] at *;omega
   rw [r,k.2] at root;exact nonzero_product _ _ (nonzero_product _ _ nz s) be root

/-- x=4Q in the actual Schwinger basis, including the correct arbitrary
paired face labels (m+p,m+p,m,m). Consequently |Q|≥(m+1)/16.
The exact zero orientation for even m is deliberately NOT excluded. -/
theorem nonzero_measured_gap (m p:Nat) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q)
 (x:R) (nz:x≠0)
 (phys:∃f:Nat→R,eigen m (fun k=>e.f (u m p k)) (fun k=>e.f (v m p k)) x f ∧ ∃k,k≤m ∧ f k≠0) :
 (e.f ((m:Rat)+1))^2≤16*x^2 := by
 have r:=(measured_spectrum m p e pos x).1.mp phys
 have same:bond (fun k=>e.f (u m p k)) (fun k=>e.f (v m p k))=(fun k=>e.f (ell m p k)):=by
   funext k;cases k with
   | zero=>exact e.zero.symm
   | succ k=>exact (e.mul _ _).symm
 rw [same] at r
 have lower:=root_budget m p e pos x nz r
 have upper:=monotone e pos _ _ (frobenius m p)
 have e16:=inc_sixteen e
 rw [e.mul,inc_sq,e16] at upper
 let a:R:=e.f ((m:Rat)+1);let T:=e.f (LQG.Geometry.PairedInverseBudget.total m p)
 change 1≤x^2*T at lower
 change (a*a)*T≤16 at upper
 have A:=OrderedRing.mul_nonneg (nonnegative_square a) (show 0≤x^2*T-1 by grind)
 have D:=OrderedRing.mul_nonneg (nonnegative_square x) (show 0≤16-(a*a)*T by grind)
 change a^2≤16*x^2
 grind
#print axioms root_budget
#print axioms nonzero_measured_gap
end LQG.Geometry.PairedPhysicalGap
