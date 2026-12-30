import LQG.Geometry.PairedVolumeSpectralReadout
import LQG.Geometry.PairedOppositeAngle
/-! Taking just two opposite face spins to infinity need not localize
the other dihedral angle. For two microscopic half-spin faces, both
extremal volume states have a fixed, broad binary small-face angle law,
for every size of the larger pair. -/
namespace LQG.Geometry.MicroscopicFaceLimit
open Lean.Grind Std LQG.Geometry.PairedVolumeTrace LQG.Geometry.PairedVolumeSpectralReadout
open LQG.Geometry.VolumeEigenWeights LQG.Geometry.VolumeEigenChannel
open LQG.Geometry.VolumeSpectralPolynomials LQG.Geometry.HermitianSpinorCriterion
set_option maxHeartbeats 1550000

theorem physical_bond (p:Nat) : u 1 p 0*v 1 p 0=((p:Rat)+2)^2-1 := by
 have h:=weight_product 1 p 0
 simp only [LQG.Geometry.FourFaceVolumeTrace.wt,ell] at h;grind

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem one_bond (x:R) (U V:Nat→R) (hu:0<U 0) (hv:0<V 0)
 (hx:poly (bond U V) x 2=0) :
 x^2=U 0*V 0 ∧ weight U V x 0=1 ∧ weight U V x 1=1 ∧ total U V x 1=2 := by
 change x*x-U 0*V 0*1=0 at hx
 have a:weight U V x 0=1 := by
   have z:=coordinate U V x 0 (fun k hk=>by omega) (fun k hk=>by omega)
   simp only [bondProd,prodE,poly] at z;grind
 have b:weight U V x 1=1 := by
   have z:=coordinate U V x 1 (fun k hk=>by rw [show k=0 by omega];grind) (fun k hk=>by rw [show k=0 by omega];grind)
   simp only [bondProd,prodE,poly] at z
   have pos:=OrderedRing.mul_pos hu hv
   apply cancelF _ _ (U 0*V 0) (by grind);grind
 exact ⟨by grind,a,b,by simp only [total,a,b];grind⟩

/-- Return signed physical spectral scale (x=4Q), and both channel
probabilities, not their incoherent average across the two signs. -/
theorem physical_half_pair (p:Nat) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q) (x:R) :
 let U:=fun k=>e.f (u 1 p k);let V:=fun k=>e.f (v 1 p k)
 (∃f:Nat→R,eigen 1 U V x f ∧ ∃k,k≤1 ∧ f k≠0) →
 x^2=e.f (((p:Rat)+2)^2-1) ∧
 2*(weight U V x 0/total U V x 1)=1 ∧ 2*(weight U V x 1/total U V x 1)=1 := by
 intro U V he
 have root:poly (bond U V) x 2=0:=(measured_spectrum 1 p e pos x).1.mp he
 have a:=one_bond x U V (pos _ ((positive_hops 1 p 0).1 (by decide))) (pos _ (positive_hops 1 p 0).2) root
 have bond:U 0*V 0=e.f (((p:Rat)+2)^2-1) := by dsimp [U,V];rw [←e.mul,physical_bond]
 have nonzero:(2:R)≠0:=by have z:=OrderedRing.zero_lt_one (R:=R);grind
 have z:=Field.mul_inv_cancel nonzero
 exact ⟨a.1.trans bond,by rw [a.2.1,a.2.2.2,Field.div_eq_mul_inv];grind,by rw [a.2.2.1,a.2.2.2,Field.div_eq_mul_inv];grind⟩

/-- For the small pair, eigenvalues of 3 cos(theta) are directly
the two magnetic 4-dot eigenvalues. Exact mean -1/3 and variance 4/9
at both endpoints, independent of excess partner spin. -/
theorem measured_noise (P0 P1:R) (z:2*P0=1) (o:2*P1=1) :
 let A:Rat:=LQG.Geometry.PairedOppositeAngle.fourDot 1 0
 let B:Rat:=LQG.Geometry.PairedOppositeAngle.fourDot 1 1
 A= -3 ∧ B=1 ∧
 (-3*P0+P1:R)= -1 ∧ (9*P0+P1)-(-3*P0+P1)^2=4 := by
 obtain ⟨a,b⟩:=LQG.Geometry.PairedOppositeAngle.half_axes
 have e:(-3*P0+P1:R)= -1:=by grind
 exact ⟨a,b,e,by rw [e];grind⟩
#print axioms physical_half_pair
#print axioms measured_noise
end LQG.Geometry.MicroscopicFaceLimit
