import LQG.Kinematics.UniqueGeometricTransport
import LQG.Kinematics.GeometricImageHaarGraph
/-! A pure geometric two-sided chart condition, without any seed action,
induces a normalized generalized holonomy pullback. Sign handling at the
base uses multiplication of ordered SU(2) path products, never continuity
of the sampled connection or commutativity. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
variable (F:Point≃ₜPoint) (h:HasGerms F)
def packet (c:Track) {a b:ℝ} (dir:a ≤ b):OrderedPath F c a b:=(ordered_subdivision F c (h c) a b dir).some
def forward (c:Track) {a b:ℝ} (dir:a ≤ b) (z:Pin.Seed):SU2:=value (packet F h c dir) z
theorem equal_time (c:Track) (a:ℝ) (z:Pin.Seed):forward F h c (le_refl a) z=1:=no_length _ rfl _
theorem compose_forward (c:Track) {a b d:ℝ} (ab:a ≤ b) (bd:b ≤ d) (z:Pin.Seed):
    forward F h c ab z*forward F h c bd z=forward F h c (ab.trans bd) z:=by
  exact (glued (packet F h c ab) (packet F h c bd) z).symm.trans (well_defined _ _ z)
def base (c:Track) (t:ℝ) (z:Pin.Seed):SU2:=if dir:0 ≤ t then forward F h c dir z else (forward F h c (le_of_not_ge dir) z)⁻¹
theorem base_zero (c:Track) (z:Pin.Seed):base F h c 0 z=1:=by rw [base,dif_pos le_rfl,equal_time]
theorem quotient (c:Track) {s t:ℝ} (dir:s ≤ t) (z:Pin.Seed):
    (base F h c s z)⁻¹*base F h c t z=forward F h c dir z:=by
  by_cases above:0 ≤ s
  · have hi:=above.trans dir;rw [base,base,dif_pos above,dif_pos hi,←compose_forward F h c above dir,inv_mul_cancel_left]
  · by_cases middle:0 ≤ t
    · rw [base,base,dif_neg above,dif_pos middle,inv_inv];exact compose_forward F h c _ _ z
    · rw [base,base,dif_neg above,dif_neg middle,inv_inv,←compose_forward F h c dir (le_of_not_ge middle),mul_inv_cancel_right]
def lift (z:Pin.Seed) (i:Pin.Flag):SU2:=base F h i.1 i.2.val z
theorem at_lift (z:Pin.Seed) (c:Track) (t:ℝ):Pin.atParam (lift F h z) c t=base F h c t z:=by
  by_cases eq:t=0
  · subst t;rw [Pin.at_zero,base_zero]
  · change Pin.atParam (lift F h z) c (⟨t,eq⟩:Pin.Nonzero).val=_;rw [Pin.at_ne];rfl
theorem positive_lift (z:Pin.Seed) (c:Track) {s t:ℝ} (dir:s ≤ t):
    rel (lift F h z) c s t=forward F h c dir z:=by rw [rel,at_lift,at_lift,quotient]
theorem along (z:Pin.Seed) (c d:Track) {s t:ℝ} (onCarrier:∀r∈uIcc s t,On F c d r):
    rel (lift F h z) c s t=rel z d (par F c d s) (par F c d t):=by
  by_cases dir:s ≤ t
  · rw [positive_lift F h z c dir];exact single_chart _ d (fun r hr=>onCarrier r (mem_uIcc_of_le hr.1 hr.2)) z
  · have le:t ≤ s:=le_of_not_ge dir
    have rev:rel (lift F h z) c t s=rel z d (par F c d t) (par F c d s):=(positive_lift F h z c le).trans
      (single_chart _ d (fun r hr=>onCarrier r (mem_uIcc_of_ge hr.1 hr.2)) z)
    simpa only [rel,mul_inv_rev,inv_inv] using congrArg Inv.inv rev
def Oriented (F:Point≃ₜPoint):Prop:=∀c r s,∃d j,On F c d r ∧ (∀ᶠq in germ s r,On F c d q) ∧ Tendsto (par F c d) (germ s r) (germ j (par F c d r))
theorem forget {F:Point≃ₜPoint} (b:Oriented F):HasGerms F:=by intro c r s;obtain ⟨d,_,_,im,_⟩:=b c r s;exact ⟨d,im⟩
theorem local_lift {F:Point≃ₜPoint} (b:Oriented F):Local F (lift F (forget b)):=by
  intro c r s;obtain ⟨d,j,root,im,dir⟩:=b c r s
  exact ⟨d,j,root,im,dir,fun z=>(side_intervals im).mono (fun q region=>along F _ z c d region)⟩
#print axioms compose_forward
#print axioms along
#print axioms local_lift
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
