import LQG.Kinematics.WilsonTracePhysicalInner
/-! Exact coset-counted Gauss-plus-spatial physical inner product
for finite packets of arbitrary embedded Wilson trace fibers. Distinct
ambient placements are counted once, after the actual residual
orthogonal projection; never sum over an infinite raw stabilizer. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
open PL Set Filter MeasureTheory
open scoped InnerProductSpace DirectSum
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
local instance : CompleteSpace V:=SpinChart.fixed_closed.completeSpace_coe
local instance (s:Shape):CompleteSpace (fiber s):=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
theorem recover_trace (m:Shape) (p:Test):(fiber m).orthogonalProjectionOnto (assemble p)=p m:=by
  induction p using DirectSum.induction_on with
  | zero=>simp
  | add a b ha hb=>rw [map_add,map_add,ha,hb];rfl
  | of t v=>
    change (fiber m).orthogonalProjectionOnto (assemble (atom t v))=_
    rw [show assemble (atom t v)=v.val from DirectSum.toModule_lof ..]
    by_cases e:t=m
    · subst t;rw [DirectSum.of_eq_same];exact (fiber m).orthogonalProjectionOnto_mem_subspace_eq_self v
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm e)];apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      exact ((fiber m).mem_orthogonal v.val).mpr (fun x hx=>perpendicular (Ne.symm e) hx v.property)
theorem kinematic_injective:Function.Injective assemble:=by
  intro a b h;apply DFinsupp.ext;intro s;rw [←recover_trace s a,←recover_trace s b,h]
abbrev Position (s:Shape):=G ⧸ Little s
def put (s:Shape):Position s→Shape:=MulAction.ofQuotientStabilizer G s
theorem put_inj (s:Shape):Function.Injective (put s):=MulAction.injective_ofQuotientStabilizer G s
theorem put_mk (s:Shape) (F:G):put s (QuotientGroup.mk F)=F•s:=rfl
theorem put_out (s:Shape) (q:Position s):q.out•s=put s q:=by rw [←put_mk,QuotientGroup.out_eq']
def coefficient (s:Shape) (x:fiber s) (m:Shape) (y:fiber m) (q:Position s):ℂ:=inner ℂ (U q.out (project s x.val).val) y.val
theorem count (s m:Shape) (x:fiber s) (y:fiber m):
    HasSum (coefficient s x m y) (inner ℂ (red s x.val) (red m y.val)):=by
  have van (q:Position s) (miss:put s q≠m):coefficient s x m y q=0:=
    perpendicular (fun eq=>miss ((put_out s q).symm.trans eq)) (moves q.out (project s x.val).property.1) y.property
  by_cases eq:cls m=cls s
  · obtain ⟨F,e⟩:=(match_iff m s).mp eq;let q:Position s:=QuotientGroup.mk F
    have here:put s q=m:=e
    have off (r:Position s) (hr:r≠q):coefficient s x m y r=0:=van r (fun p=>hr (put_inj s (p.trans here.symm)))
    have h:=hasSum_single (f:=coefficient s x m y) q off;unfold coefficient at h
    exact (move_inner q.out ((put_out s q).trans here) x.val y.val) ▸ h
  · have no (q:Position s):put s q≠m:=fun e=>eq ((match_iff m s).mpr ⟨q.out,(put_out s q).trans e⟩)
    have z:coefficient s x m y=(fun _=>(0:ℂ)):=funext (fun q=>van q (no q))
    have inner0:inner ℂ (red s x.val) (red m y.val)=0:=by
      change inner ℂ (lp.single (E:=fun o:Orbit=>stationary (rep o)) 2 (cls s) _) (red m y.val)=_
      rw [lp.inner_single_left,reduction_else m _ (Ne.symm eq)];exact inner_zero_right (𝕜:=ℂ) (project (rep (cls s)) (U (send s) x.val))
    rw [z,inner0];exact hasSum_zero
def form (p r:Test):ℂ:=inner ℂ (rig p) (rig r)
theorem expansion (p:Test):rig p=∑s∈p.support,red s (p s).val:=by
  have eq:∑s∈p.support,atom s (p s)=p:=DirectSum.sum_support_of p
  have q:=congrArg rig eq;simp only [map_sum,rig_atom] at q;exact q.symm
theorem packet_sum (p r:Test):form p r=∑s∈p.support,∑m∈r.support,∑'q:Position s,coefficient s (p s) m (r m) q:=by
  rw [form,expansion p,expansion r];simp only [sum_inner,inner_sum,(count ..).tsum_eq];rw [Finset.sum_comm]
theorem null_iff (p:Test):form p p=0 ↔ ∀o:Orbit,(rig p) o=0:=by
  rw [form,inner_self_eq_zero];constructor
  · intro h o;rw [h];rfl
  · intro h;apply lp.ext;exact funext h
#print axioms kinematic_injective
#print axioms count
#print axioms packet_sum
#print axioms null_iff
end LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
