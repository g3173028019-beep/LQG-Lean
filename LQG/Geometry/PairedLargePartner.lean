import LQG.Geometry.PairedVolumeSpectralReadout
/-! Exact singular large-spin regime: leave the smaller pair fixed and
increase only the other two face areas. At fixed smaller spin the entire
rescaled orientation characteristic polynomial has a regular expansion
in inverse squared larger spin, not a limit to a point measure. -/
namespace LQG.Geometry.PairedLargePartner
open Lean.Grind LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.PairedVolumeTrace
open LQG.Geometry.VolumeSpectralPolynomials LQG.Geometry.VolumeEigenChannel
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.HermitianSpinorCriterion
set_option maxHeartbeats 1900000

def limitingLink (m:Nat) : Nat→Rat
 | 0=>0 | k+1=>((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2)/(wt k*wt (k+1))
def cutoff (m p:Nat) : Rat := ((m:Rat)+p+1)^2

theorem doubleLink (m p s:Nat) :
 ell m p s=limitingLink m s*(cutoff m p-(s:Rat)^2) := by
 cases s with
 | zero=>simp [ell,limitingLink] <;> grind
 | succ k=>
   apply cancel _ _ (wt k*wt (k+1)) (productNz _ _ (wtPos k) (wtPos _))
   have z:wt k*wt (k+1)*limitingLink m (k+1)=((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2):=divide _ _ (productNz _ _ (wtPos k) (wtPos _))
   have e:=weight_product m p k
   calc _ = (((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2))*(cutoff m p-((k+1:Nat):Rat)^2) := by simp only [cutoff,Semiring.natCast_succ];grind
        _ = _ := by rw [←z];grind

variable {R:Type} [Field R]
def deformed (L S:Nat→R) (z:R) (k:Nat) := L k*(1-z*S k)
def correction (L S:Nat→R) (z x:R):Nat→R
 | 0=>0 | 1=>0 | k+2=>x*correction L S z x (k+1)-L (k+1)*correction L S z x k+
        L (k+1)*S (k+1)*poly (deformed L S z) x k

/-- Explicit polynomial first-difference quotient in the deformation
parameter. This identity holds even at z=0; there is no division by z. -/
theorem exact_remainder (L S:Nat→R) (z x:R) (n:Nat) :
 poly (deformed L S z) x n=poly L x n+z*correction L S z x n := by
 have h (k:Nat):poly (deformed L S z) x k=poly L x k+z*correction L S z x k ∧
    poly (deformed L S z) x (k+1)=poly L x (k+1)+z*correction L S z x (k+1) := by
   induction k with
   | zero=>simp [poly,correction] <;> grind
   | succ k ih=>
     refine ⟨ih.2,?_⟩
     simp only [poly,correction,deformed]
     rw [ih.1,ih.2];grind
 exact (h n).1

theorem rescale (L H:Nat→R) (B x:R) (r:∀k,L k=B^2*H k) (m:Nat) :
 poly L (B*x) m=B^m*poly H x m := by
 have a (k:Nat):poly L (B*x) k=B^k*poly H x k ∧ poly L (B*x) (k+1)=B^(k+1)*poly H x (k+1) := by
   induction k with
   | zero=>simp [poly] <;> grind
   | succ k ih=>refine ⟨ih.2,?_⟩
                simp only [poly,ih.1,ih.2,r,Semiring.pow_succ];grind
 exact (a m).1

theorem physical (m p:Nat) (e:Inclusion Rat R) (x:R) :
 let B:=e.f ((m:Rat)+p+1);let L:=fun s=>e.f (limitingLink m s)
 let S:=fun s:Nat=>e.f ((s:Rat)^2);let z:=(B^2)⁻¹
 poly (fun s=>e.f (ell m p s)) (B*x) (m+1)=
 B^(m+1)*(poly L x (m+1)+z*correction L S z x (m+1)) := by
 intro B L S z
 have bn:B^2=e.f (cutoff m p):=by dsimp [B,cutoff];rw [inc_sq];grind
 have bpos:0<cutoff m p := by
   have a:=OrderedRing.natCast_nonneg (R:=Rat) (a:=m);have b:=OrderedRing.natCast_nonneg (R:=Rat) (a:=p)
   have t:0<(m:Rat)+p+1:=by grind
   have q:=OrderedRing.mul_pos t t;unfold cutoff;grind
 have ne:B^2≠0:=by intro h;rw [bn,←e.zero] at h;have z:=e.injective h;grind
 have inv:=Field.mul_inv_cancel ne
 have eq (s:Nat):e.f (ell m p s)=B^2*deformed L S z s := by
   rw [doubleLink,e.mul,inc_sub,←bn];change L s*(B^2-S s)=B^2*(L s*(1-z*S s))
   dsimp [z];grind
 rw [rescale _ (deformed L S z) B x eq,exact_remainder]
#print axioms physical
end LQG.Geometry.PairedLargePartner
