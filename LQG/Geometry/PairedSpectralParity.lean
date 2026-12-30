import LQG.Geometry.PairedVolumeMetric
/-! Exact signed-spectrum symmetry and zero-volume selection for unequal
spin pairs. Raising the larger pair never changes the integer vs
half-integer nullity criterion of the smaller pair. -/
namespace LQG.Geometry.PairedSpectralParity
open Lean.Grind Std LQG.Geometry.VolumeSpectralPolynomials LQG.Geometry.VolumeEigenWeights
open LQG.Geometry.VolumeEigenChannel LQG.Geometry.PairedVolumeSpectralReadout
open LQG.Geometry.PairedVolumeTrace LQG.Geometry.HermitianSpinorCriterion
set_option maxHeartbeats 1400000
variable {R:Type} [Field R]

theorem reflection (L:Nat→R) (x:R) (k:Nat) :
 poly L (-x) k=(-1:R)^k*poly L x k := by
 have h (k:Nat):poly L (-x) k=(-1:R)^k*poly L x k ∧
   poly L (-x) (k+1)=(-1:R)^(k+1)*poly L x (k+1) := by
   induction k with
   | zero=>simp [poly] <;> grind
   | succ k ih=>refine ⟨ih.2,?_⟩
                simp only [poly,ih.1,ih.2,Semiring.pow_succ];grind
 exact (h k).1
def oddprod (L:Nat→R) : Nat→R | 0=>1 | t+1=> -L (2*t+1)*oddprod L t
theorem zero_transfer (L:Nat→R) (t:Nat) :
 poly L 0 (2*t)=oddprod L t ∧ poly L 0 (2*t+1)=0 := by
 induction t with
 | zero=>simp [oddprod,poly]
 | succ t ih=>
   rw [show 2*(t+1)=2*t+2 by omega]
   constructor
   · simp only [poly,oddprod,ih.1,ih.2];grind
   · change 0*poly L 0 (2*t+2)-L (2*t+2)*poly L 0 (2*t+1)=0
     rw [ih.2];grind

theorem odd_nz (L:Nat→R) (t:Nat) (hn:∀i,i<t→L (2*i+1)≠0) : oddprod L t≠0 := by
 induction t with
 | zero=>exact Ne.symm Field.zero_ne_one
 | succ t ih=>
   intro z;change -L (2*t+1)*oddprod L t=0 at z
   have q:=ih (fun i hi=>hn i (by omega));apply hn t (by omega)
   apply cancelF _ 0 _ q;grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem physical_nullity (m p:Nat) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q) :
 let U:=fun k=>e.f (u m p k);let V:=fun k=>e.f (v m p k)
 (∃f:Nat→R,eigen m U V 0 f ∧ ∃k,k≤m ∧ f k≠0) ↔ m%2=0 := by
 intro U V
 have s:=(measured_spectrum m p e pos 0).1
 change (∃f:Nat→R,eigen m U V 0 f ∧ ∃k,k≤m ∧ f k≠0) ↔ poly (bond U V) 0 (m+1)=0 at s
 rw [s]
 by_cases ev:m%2=0
 · have z:=(zero_transfer (bond U V) (m/2)).2
   rw [show 2*(m/2)+1=m+1 by omega] at z;exact ⟨fun _=>ev,fun _=>z⟩
 · have z:=(zero_transfer (bond U V) ((m+1)/2)).1
   rw [show 2*((m+1)/2)=m+1 by omega] at z
   have n:=odd_nz (bond U V) ((m+1)/2) (fun i hi=>by
     have a:=pos _ ((positive_hops m p (2*i)).1 (by omega))
     have b:=pos _ (positive_hops m p (2*i)).2
     have g:=OrderedRing.mul_pos a b
     change U (2*i)*V (2*i)≠0;dsimp [U,V];grind)
   exact ⟨fun h=>False.elim (n (z ▸ h)),fun h=>False.elim (ev h)⟩
#print axioms physical_nullity
end LQG.Geometry.PairedSpectralParity
