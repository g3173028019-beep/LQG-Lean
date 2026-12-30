import LQG.Geometry.UnequalHeronCoordinates
import LQG.Geometry.PairedVolumeSpectralReadout
/-! Nonzero signed volume gap for arbitrary raw four-spin occupancies,
starting with the two hopping coefficients obtained from actual magnetic
Schwinger contractions. Possible zero eigenvectors are not removed. -/
namespace LQG.Geometry.UnequalMagneticVolumeGap
open Lean.Grind Std
set_option maxRecDepth 8192
open LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.UnequalHeronCoordinates LQG.Geometry.UnequalVolumeColumns
open LQG.Geometry.FourSpinLabelGap (physicalBond four_spin_gap)
open LQG.Geometry.UnequalJacobiCrossing (R)
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.LegendreSchwingerChart (cancel)
open LQG.Geometry.VolumeSpectralPolynomials LQG.Geometry.VolumeEigenChannel
open LQG.Geometry.HermitianSpinorCriterion
def wt (m:Spins) (k:Nat):Rat:=2*(k:Rat)+g m+1
def upv (m:Spins) (k:Nat):Rat:=high (n m) (a m) (c m) (g m) (k:Rat)/wt m k
def dnv (m:Spins) (k:Nat):Rat:=low (n m) (a m) (e m) (g m) ((k:Rat)+1)/wt m (k+1)
theorem facts (m:Spins):0≤n m ∧ 0≤a m ∧ 0≤c m ∧ 0≤e m ∧ 0≤g m:=by
 have x:=OrderedRing.natCast_nonneg (R:=Rat) (a:=rankDegree m)
 have y:=OrderedRing.natCast_nonneg (R:=Rat) (a:=A m)
 have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=C m)
 have t:=OrderedRing.natCast_nonneg (R:=Rat) (a:=E m)
 exact ⟨x,y,z,t,by change 0≤(C m:Rat)+(E m:Rat);grind⟩
theorem wtpos (m:Spins) (k:Nat):0<wt m k:=by
 have h:0≤g m:=(facts m).2.2.2.2
 have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k);unfold wt;grind
theorem up_id (m:Spins) (k:Nat):wt m k*upv m k=high (n m) (a m) (c m) (g m) k:=divide _ _ (by have h:=wtpos m k;grind)
theorem dn_id (m:Spins) (k:Nat):wt m (k+1)*dnv m k=low (n m) (a m) (e m) (g m) ((k:Rat)+1):=divide _ _ (by have h:=wtpos m (k+1);grind)
theorem dnpos (m:Spins) (k:Nat):0<dnv m k:=by
 obtain ⟨hn,ha,_,he,hg⟩:=facts m
 have kn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 let b:Rat:=(k:Rat)+1
 have b0:0<b:=by dsimp [b];grind
 have x:=OrderedRing.mul_pos b0 (show 0<b+e m by grind)
 have y:=OrderedRing.mul_pos x (show 0<n m+b+g m+1 by grind)
 have z:=OrderedRing.mul_pos y (show 0<n m+a m+b+g m+1 by grind)
 have v:=dn_id m k;change wt m (k+1)*dnv m k=b*(b+e m)*(n m+b+g m+1)*(n m+a m+b+g m+1) at v
 rw [←v] at z;have po:=OrderedRing.mul_pos_iff.mp z;have w:=wtpos m (k+1);grind

theorem factors_id (n a c e g b:Rat):
 high n a c g (b-1)*low n a e g b=
 (b*(b+c)*(b+e)*(b+g))*((n+1-b)*(n+a+1-b)*(n+b+g+1)*(n+a+b+g+1)):=by
 unfold high low R;grind
theorem regroup (x y p q:Rat):(x*y)*(p*q)=(x*p)*(y*q):=by grind
theorem link (m:Spins) (T:Nat) (h:admissible m T) (k:Nat):
 upv m k*dnv m k=physicalBond (m .a) (m .b) (m .c) (m .d) (physical_cut m T h).1 (k+1):=by
 let b:Rat:=(k:Rat)+1;let j:=left0 m+b
 have side:=sides m T h;have s:2*left0 m=g m:=side.1
 have bpos:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k);have h0:=FourSpinLabelGap.half_nonneg (FourSpinLabelGap.lo (m .a) (m .b) (m .c) (m .d))
 change 0≤left0 m at h0
 have j1:1≤j:=by dsimp [j,b];grind
 have nz:4*j^2-1≠0:=by have h:=LQG.Geometry.PairedGapFactors.phi_denom j j1;grind
 have w:4*j^2-1=wt m k*wt m (k+1):=by
   simp only [wt,Semiring.natCast_succ];dsimp only [j,b];rw [←s];grind
 change upv m k*dnv m k=(LQG.Geometry.HeronReducedFlux.triangle _ _ (left0 m+((k+1:Nat):Rat))*
                          LQG.Geometry.HeronReducedFlux.triangle _ _ (left0 m+((k+1:Nat):Rat)))/(4*(left0 m+((k+1:Nat):Rat))^2-1)
 simp only [Semiring.natCast_succ]
 apply cancel _ _ (4*j^2-1) nz
 rw [divide _ _ nz,w,regroup,up_id,dn_id]
 have B:=factors_id (n m) (a m) (c m) (e m) (g m) b
 rw [show b-1=(k:Rat) by dsimp [b];grind] at B
 exact B.trans (product m T h b).symm

theorem same_poly {F:Type} [CommRing F] (A B:Nat→F) (h:∀k,A (k+1)=B (k+1)) (x:F) (s:Nat):
 poly A x s=poly B x s:=by
 have both (k:Nat):poly A x k=poly B x k ∧ poly A x (k+1)=poly B x (k+1):=by
   induction k with
   | zero=>exact ⟨rfl,rfl⟩
   | succ k ih=>exact ⟨ih.2,by simp only [poly,h,ih.1,ih.2]⟩
 exact (both s).1

variable {F:Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
/-- Condition on an actual finite eigenwave (not on being a root of a
Heron polynomial). After unit phase on alternating cut rows this is 4Q.
A raw magnetic asymmetry at any of the four faces is allowed. -/
theorem measured_gap (m:Spins) (T:Nat) (h:admissible m T) (i:Inclusion Rat F) (pos:∀q:Rat,0<q→0<i.f q)
 (x:F) (nz:x≠0) (phys:∃f:Nat→F,eigen (rankDegree m) (fun k=>i.f (upv m k)) (fun k=>i.f (dnv m k)) x f ∧ ∃k,k≤rankDegree m ∧ f k≠0):
 (i.f (right0 m))^2≤16*x^2:=by
 let P:=physicalBond (m .a) (m .b) (m .c) (m .d) (physical_cut m T h).1
 let L:=bond (fun k=>i.f (upv m k)) (fun k=>i.f (dnv m k))
 have w:= (physical_cut m T h).2
 have l (k:Nat):L (k+1)=i.f (P (k+1)):=by change i.f _*i.f _=i.f _;rw [←i.mul,link m T h]
 have root:= (exact_spectrum (rankDegree m) (fun k=>i.f (upv m k)) (fun k=>i.f (dnv m k)) x
   (fun k _=>by have z:=pos _ (dnpos m k);grind)).mp phys
 change poly L x (rankDegree m+1)=0 at root
 rw [same_poly L (fun j=>i.f (P j)) l,←w] at root
 exact four_spin_gap _ _ _ _ (physical_cut m T h).1 i pos x nz root
#print axioms link
#print axioms measured_gap
end LQG.Geometry.UnequalMagneticVolumeGap
