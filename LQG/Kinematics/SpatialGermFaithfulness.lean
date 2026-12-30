import LQG.Kinematics.SpatialPathGermLift
/-! The spatial identity has exactly one admissible lift on all based
relative holonomies. The proof never assumes continuity of individual
generalized AL connections: the ratio of two local parallel transports
is locally constant and the parameter line is connected. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem unique_identity (T:Pin.Seed→Pin.Seed) (h:Local id T):T=id:=by
  funext z i;let c:=i.1
  let ratio (r:ℝ):SU2:=Pin.atParam (T z) c r*(Pin.atParam z c r)⁻¹
  have side (r:ℝ) (s:Side):∀ᶠq in germ s r,ratio q=ratio r:=by
    obtain ⟨d,t,b⟩:=h c r s
    have e:d=c:=carrier_unique s r b.image
    subst d;filter_upwards [b.transport z] with q hp
    simp only [par,id_eq,coord_point] at hp
    unfold rel at hp
    calc ratio q=Pin.atParam (T z) c r*((Pin.atParam (T z) c r)⁻¹*Pin.atParam (T z) c q)*(Pin.atParam z c q)⁻¹:=by dsimp [ratio];group
         _=ratio r:=by rw [hp];dsimp [ratio];group
  have lc:IsLocallyConstant ratio:=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr;intro r
    have both:∀ᶠq in 𝓝[Iic r] r ⊔ 𝓝[Ici r] r,ratio q=ratio r:=eventually_sup.mpr ⟨side r .left,side r .right⟩
    rwa [←nhdsWithin_union,Iic_union_Ici,nhdsWithin_univ] at both
  have eq:=lc.apply_eq_of_preconnectedSpace i.2.val 0
  dsimp [ratio] at eq;rw [Pin.at_ne,Pin.at_ne,Pin.at_zero,Pin.at_zero,inv_one,mul_one] at eq
  exact mul_inv_eq_one.mp eq
#print axioms unique_identity
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
