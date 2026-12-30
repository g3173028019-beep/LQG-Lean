import LQG.Kinematics.WilsonStabilizerProjection
import Mathlib.Algebra.DirectSum.Module
/-! Orbit reduction for moving-cut Wilson loops. One fiber per actual
ambient orbit of unparametrized spatial traces, normalized by the
orthogonal projection for its full stabilizer. The dense kinematic
test domain here is the Wilson subspace, not all multivalent spin nets. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
open PL Set Filter MeasureTheory
open scoped InnerProductSpace DirectSum
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
abbrev Orbit:=Quotient (MulAction.orbitRel G Shape)
def cls (m:Shape):Orbit:=Quotient.mk _ m
def rep (o:Orbit):Shape:=o.out
theorem cls_rep (o:Orbit):cls (rep o)=o:=Quotient.out_eq _
theorem match_iff (m n:Shape):cls m=cls n ↔ ∃F:G,F•n=m:=by
  constructor
  · intro h;exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  · intro h;exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr h))
def send (s:Shape):G:=((match_iff (rep (cls s)) s).mp (cls_rep (cls s))).choose
theorem sends (s:Shape):send s•s=rep (cls s):=((match_iff (rep (cls s)) s).mp (cls_rep (cls s))).choose_spec
abbrev Target:=lp (fun o:Orbit=>stationary (rep o)) 2
def red (s:Shape):V→ₗ[ℂ]Target:=(lp.singleContinuousLinearMap ℂ (fun o:Orbit=>stationary (rep o)) 2 (cls s)).toLinearMap.comp
  ((project (rep (cls s))).toLinearMap.comp (U (send s)).toLinearMap)
theorem reduction_at (s:Shape) (x:V) (o:Orbit) (F:G) (h:F•s=rep o):(red s x) o=project (rep o) (U F x):=by
  have e:cls s=o:=((match_iff _ _).mpr ⟨F,h⟩).symm.trans (cls_rep o)
  subst o;change lp.single (E:=fun t:Orbit=>stationary (rep t)) 2 (cls s) _ (cls s)=_
  rw [lp.single_apply_self];exact representative_free _ _ (sends s) h x
theorem reduction_else (s:Shape) (x:V) {o:Orbit} (e:o≠cls s):(red s x) o=0:=lp.single_apply_ne _ _ _ e
theorem same_red (F:G) (s:Shape) (x:V):red (F•s) (U F x)=red s x:=by
  have eq:cls (F•s)=cls s:=(match_iff _ _).mpr ⟨F,rfl⟩
  apply lp.ext;funext o;by_cases e:o=cls s
  · subst o
    let A:=send s*F⁻¹
    have a:A•(F•s)=rep (cls s):=by change (send s*F⁻¹)•(F•s)=_;rw [mul_smul,inv_smul_smul,sends]
    rw [reduction_at _ _ _ A a,reduction_at _ _ _ _ (sends s),U_mul]
    change project _ (U ((send s*F⁻¹)*F) x)=_;rw [inv_mul_cancel_right]
  · rw [reduction_else _ _ (by rwa [eq]),reduction_else _ _ e]
theorem same_inner (s:Shape) (x y:V):inner ℂ (red s x) (red s y)=inner ℂ (project s x).val y:=by
  change inner ℂ (lp.single (E:=fun o:Orbit=>stationary (rep o)) 2 (cls s) (project _ (U _ x))) (lp.single 2 (cls s) (project _ (U _ y)))=_
  rw [lp.inner_single_left,lp.single_apply_self]
  have iden:(project (rep (cls s)) (U (send s) x)).val=U (send s) (project s x).val:=sends s ▸ projection_moves (send s) s x
  calc _=inner ℂ (project (rep (cls s)) (U (send s) x)).val (U (send s) y):=(stationary _).inner_orthogonalProjectionOnto_eq_of_mem_left _ _
       _=_:=by rw [iden];exact (U (send s)).inner_map_map _ _
theorem move_inner (F:G) {s t:Shape} (e:F•s=t) (x y:V):inner ℂ (red s x) (red t y)=inner ℂ (U F (project s x).val) y:=by
  subst t;rw [←same_red F s x,same_inner,projection_moves]
abbrev Test:=⨁s:Shape,fiber s
def assemble:Test→ₗ[ℂ]V:=DirectSum.toModule ℂ Shape V (fun s=>(fiber s).subtype)
def rig:Test→ₗ[ℂ]Target:=DirectSum.toModule ℂ Shape Target (fun s=>(red s).comp (fiber s).subtype)
def atom (s:Shape) (x:fiber s):Test:=DirectSum.of (fun t:Shape=>↥(fiber t)) s x
theorem rig_atom (s:Shape) (v:fiber s):rig (atom s v)=red s v.val:=DirectSum.toModule_lof ..
theorem entire_reduced_space:(LinearMap.range rig).topologicalClosure=⊤:=by
  apply top_unique;intro x _
  have lift (o:Orbit):lp.single 2 o (x o)∈LinearMap.range rig:=by
    let v:fiber (rep o):=⟨(x o).val,(x o).property.1⟩
    refine ⟨atom (rep o) v,?_⟩;rw [rig_atom];apply lp.ext;funext y;by_cases e:y=o
    · subst y;rw [reduction_at _ _ _ 1 (one_smul _ _),U_one,lp.single_apply_self]
      exact (stationary _).orthogonalProjectionOnto_mem_subspace_eq_self _
    · rw [reduction_else _ _ (by rwa [cls_rep]),lp.single_apply_ne _ _ _ e]
  apply (LinearMap.range rig).isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) x)
  exact Eventually.of_forall (fun a=>(LinearMap.range rig).le_topologicalClosure ((LinearMap.range rig).sum_mem (fun o _=>lift o)))
#print axioms reduction_at
#print axioms same_red
#print axioms move_inner
#print axioms entire_reduced_space
end LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
