import LQG.Geometry.PairedLargePartner
import LQG.Geometry.VolumeClassicalEnvelope
/-! The bond SQUARED of the physical four-face volume Jacobi matrix
factors into a monotone increasing and a monotone decreasing term. This
is considerably stronger than knowing each link is nonzero: products
of many inverse transfer steps admit non-exponential estimates. -/
namespace LQG.Geometry.PairedGapFactors
open Lean.Grind LQG.Geometry.PairedVolumeTrace LQG.Geometry.PairedLargePartner
open LQG.Geometry.VolumeClassicalEnvelope (nn_sq sqmon)
open LQG.Geometry.LegendreSchwingerChart (cancel)
open LQG.Geometry.FourFaceVolumeTrace (divide)
set_option maxHeartbeats 1400000

def phi (s:Rat):Rat:=s^4/(4*s^2-1)
def gamma (a b s:Rat):Rat:=(a^2-s^2)*(b^2-s^2)

theorem phi_denom (s:Rat) (hs:1≤s):
 0<4*s^2-1 ∧ (4*s^2-1)*phi s=s^4 ∧ s^2≤4*phi s := by
 have ss:=sqmon (show (0:Rat)≤1 by decide) hs
 have p:0<4*s^2-1:=by grind
 have e:(4*s^2-1)*phi s=s^4:=divide _ _ (by grind)
 have r:s^2≤4*phi s:=by
  apply Classical.byContradiction;intro hn
  have f:=OrderedRing.mul_pos p (show 0<s^2-4*phi s by grind);grind
 exact ⟨p,e,r⟩

theorem product_nn (a b c d:Rat) (ha:0≤a) (hb:0≤b) (hac:a≤c) (hbd:b≤d):a*b≤c*d := by
 have h:=OrderedRing.mul_nonneg (show 0≤c-a by grind) hb
 have k:=OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤d-b by grind);grind

theorem phi_increasing (x y:Rat) (hx:1≤x) (hxy:x≤y):phi x≤phi y := by
 have x0:=phi_denom x hx;have y0:=phi_denom y (by grind)
 have s0:=sqmon (show 0≤x by grind) hxy
 have s1:=sqmon (show (0:Rat)≤1 by decide) hx
 have s2:=nn_sq y
 have s3:=OrderedRing.mul_nonneg (show 0≤x^2-1 by grind) (show 0≤y^2-1 by grind)
 have H:0≤4*x^2*y^2-x^2-y^2:=by grind
 have h:=OrderedRing.mul_nonneg s0 H
 have eq:(4*x^2-1)*(4*y^2-1)*(phi y-phi x)=(y^2-x^2)*(4*x^2*y^2-x^2-y^2) := by
  have a:=x0.2.1;have b:=y0.2.1
  calc _=(4*x^2-1)*((4*y^2-1)*phi y)-(4*y^2-1)*((4*x^2-1)*phi x):=by grind
       _=_:=by rw [a,b];grind
 apply Classical.byContradiction;intro no
 have e:=OrderedRing.mul_pos (OrderedRing.mul_pos x0.1 y0.1) (show 0<phi x-phi y by grind);grind

theorem gamma_decreasing (a b x y:Rat) (x0:0≤x) (hxy:x≤y) (ha:y≤a) (hb:a≤b):
 0≤gamma a b y ∧ gamma a b y≤gamma a b x := by
 have s:=sqmon x0 hxy;have t:=sqmon (show 0≤y by grind) ha
 have u:=sqmon (show 0≤a by grind) hb
 have v:=OrderedRing.mul_nonneg t (show 0≤b^2-y^2 by grind)
 have w:=product_nn (a^2-y^2) (b^2-y^2) (a^2-x^2) (b^2-x^2) t (by grind) (by grind) (by grind)
 exact ⟨v,w⟩

theorem edge_floor (a b s:Rat) (hs:0≤s) (pos:s<a) (h:a≤b):
 a^2*(a-s)^2≤gamma a b s ∧ 0<gamma a b s := by
 have aplus:=OrderedRing.mul_nonneg (show 0≤a-s by grind) hs
 have z:=sqmon (show 0≤a by grind) h
 have e:0<a*(a-s):=OrderedRing.mul_pos (by grind) (by grind)
 have k:=product_nn (a*(a-s)) (a*(a-s)) (a^2-s^2) (b^2-s^2) (by grind) (by grind) (by grind) (by grind)
 have l:=OrderedRing.mul_pos e e
 unfold gamma;constructor <;> grind

/-- Connect these bounds to the actual magnetic transfer coefficients.
s indexes the bond between channels s−1 and s; endpoints are excluded. -/
theorem true_factor (m p k:Nat):
 ell m p (k+1)=phi ((k:Rat)+1)*gamma ((m:Rat)+1) ((m:Rat)+p+1) ((k:Rat)+1) := by
 have s0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have d:=phi_denom ((k:Rat)+1) (by grind)
 have e:=weight_product m p k
 have w: LQG.Geometry.FourFaceVolumeTrace.wt k*LQG.Geometry.FourFaceVolumeTrace.wt (k+1)=4*((k:Rat)+1)^2-1 := by
  simp only [LQG.Geometry.FourFaceVolumeTrace.wt,Semiring.natCast_succ];grind
 rw [w] at e
 apply cancel _ _ (4*((k:Rat)+1)^2-1) (by grind)
 unfold gamma
 calc _ = ((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2)*(((m:Rat)+p+1)^2-((k:Rat)+1)^2) := by grind
      _ = _:=by rw [←d.2.1];grind

#print axioms phi_increasing
#print axioms edge_floor
#print axioms true_factor
end LQG.Geometry.PairedGapFactors
