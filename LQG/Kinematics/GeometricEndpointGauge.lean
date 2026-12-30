import LQG.Kinematics.HolonomyForcesAL
/-! The local spatial holonomy rule determines endpoint gauge covariance
for every generalized connection and every gauge function, even if both
are discontinuous. Interior seam values cancel as ordered group products. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
theorem concatenate {w v p q r} (a:Runs w p q) (b:Runs v q r):Runs (w++v) p r:=by
  induction a with
  | nil p=>exact b
  | next e rest ih=>exact .next e (ih b)
theorem itinerary {F:Point≃ₜPoint} {c a b} (p:OrderedPath F c a b):
    Runs (pieces p) (F (point c a)) (F (point c b)):=by
  induction p with
  | refl r=>exact .nil _
  | @single d a b dir onTrack=>
    let v:Cell F c:=⟨a,b,dir,d,onTrack⟩
    change Runs [v.dest] (F (point c a)) (F (point c b))
    rw [←v.source_end,←v.target_end];exact .next _ (.nil _)
  | glue l r hl hr=>
    change Runs ((cells l++cells r).map Cell.dest) _ _
    rw [List.map_append];exact concatenate hl hr
variable (F:Point≃ₜPoint) (T:Pin.Seed→Pin.Seed) (b:Local F T) (g:Point→SU2) (z:Pin.Seed)
include b
theorem rising_gauge (c:Track) {s t:ℝ} (dir:s ≤ t):
    rel (T (ArcDiff.localGauge g z)) c s t=g (F (point c s))*rel (T z) c s t*(g (F (point c t)))⁻¹:=by
  let p:OrderedPath F c s t:=(ordered_subdivision F c ((geometry F T b) c) s t dir).some
  rw [←faithful_word T b p (ArcDiff.localGauge g z),←faithful_word T b p z]
  exact (itinerary p).gauge z g
theorem endpoints (c:Track) (s t:ℝ):
    rel (T (ArcDiff.localGauge g z)) c s t=g (F (point c s))*rel (T z) c s t*(g (F (point c t)))⁻¹:=by
  rcases le_total s t with a|a
  · exact rising_gauge F T b g z c a
  · simpa only [rel,mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv (rising_gauge F T b g z c a)
theorem gauge_forced:T (ArcDiff.localGauge g z)=ArcDiff.localGauge (g ∘ F) (T z):=by
  funext i
  simpa only [rel,Pin.at_zero,Pin.at_ne,Pin.src,Pin.dst,ArcDiff.localGauge,inv_one,one_mul,Function.comp_apply] using endpoints F T b g z i.1 0 i.2.val
#print axioms itinerary
#print axioms endpoints
#print axioms gauge_forced
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
