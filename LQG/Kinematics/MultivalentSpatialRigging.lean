import LQG.Kinematics.SpatialGradingReduction
/-! Coset-counted rigging on the actual arbitrary-valence positive-spin
network support spaces. The test packets embed in the kinematical
Gauss space; the positive form's completion is precisely the l² sum
of all stabilizer-fixed graph fibers over their actual ambient orbits. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Graded.System
open PL Set Filter MeasureTheory TraceSpace
open scoped InnerProductSpace DirectSum
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable (D:System)
def term (s:Shape) (x:D.space s) (t:Shape) (y:D.space t) (q:Position s):ℂ:=inner ℂ (TraceSpace.U q.out (D.back s x.val)) y.val
theorem cosets (s t:Shape) (x:D.space s) (y:D.space t):
    HasSum (D.term s x t y) (inner ℂ (D.emit s x.val) (D.emit t y.val)):=by
  have van (q:Position s) (miss:put s q≠t):D.term s x t y q=0:=
    D.ortho (fun eq=>miss ((put_out s q).symm.trans eq)) (D.moves q.out (D.back_in s x.val)) y.property
  by_cases eq:cls t=cls s
  · obtain ⟨F,e⟩:=(match_iff t s).mp eq;let q:Position s:=QuotientGroup.mk F
    have here:put s q=t:=e
    have off (r:Position s) (hr:r≠q):D.term s x t y r=0:=van r (fun p=>hr (put_inj s (p.trans here.symm)))
    rw [D.matched q.out ((put_out s q).trans here)];exact hasSum_single (f:=D.term s x t y) q off
  · have no (q:Position s):put s q≠t:=fun e=>eq ((match_iff t s).mpr ⟨q.out,(put_out s q).trans e⟩)
    have z:D.term s x t y=(fun _=>(0:ℂ)):=funext (fun q=>van q (no q))
    have inner0:inner ℂ (D.emit s x.val) (D.emit t y.val)=0:=by
      change inner ℂ (lp.single (E:=fun o:Orbit=>D.invariant o) 2 (cls s) _) (D.emit t y.val)=_
      rw [lp.inner_single_left,D.elsewhere t _ (Ne.symm eq)];exact inner_zero_right (𝕜:=ℂ) (D.projector (cls s) (TraceSpace.U (send s) x.val))
    rw [z,inner0];exact hasSum_zero
abbrev Packets:=⨁s:Shape,D.space s
def basis (s:Shape) (v:D.space s):D.Packets:=DirectSum.of _ s v
def embed:D.Packets→ₗ[ℂ]V:=DirectSum.toModule ℂ Shape V (fun s=>(D.space s).subtype)
def shrink:D.Packets→ₗ[ℂ]D.Reduced:=DirectSum.toModule ℂ Shape D.Reduced (fun s=>(D.emit s).comp (D.space s).subtype)
theorem shrunk (s:Shape) (v:D.space s):D.shrink (D.basis s v)=D.emit s v.val:=DirectSum.toModule_lof ..
local instance : CompleteSpace V:=SpinChart.fixed_closed.completeSpace_coe
local instance (s:Shape):CompleteSpace (D.space s):=(D.closed s).completeSpace_coe
theorem original (m:Shape) (p:D.Packets):(D.space m).orthogonalProjectionOnto (D.embed p)=p m:=by
  induction p using DirectSum.induction_on with
  | zero=>simp
  | add a b ha hb=>rw [map_add,map_add,ha,hb];rfl
  | of t v=>
    change (D.space m).orthogonalProjectionOnto (D.embed (D.basis t v))=_
    rw [show D.embed (D.basis t v)=v.val from DirectSum.toModule_lof ..]
    by_cases e:t=m
    · subst t;rw [DirectSum.of_eq_same];exact (D.space m).orthogonalProjectionOnto_mem_subspace_eq_self v
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm e)];apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      exact ((D.space m).mem_orthogonal v.val).mpr (fun x hx=>D.ortho (Ne.symm e) hx v.property)
theorem faithful:Function.Injective D.embed:=by intro a b h;apply DFinsupp.ext;intro s;rw [←D.original s a,←D.original s b,h]
theorem expands (p:D.Packets):D.shrink p=∑s∈p.support,D.emit s (p s).val:=by
  have eq:∑s∈p.support,D.basis s (p s)=p:=DirectSum.sum_support_of p
  have q:=congrArg D.shrink eq;simp only [map_sum,D.shrunk] at q;exact q.symm
theorem physical (p r:D.Packets):inner ℂ (D.shrink p) (D.shrink r)=
    ∑s∈p.support,∑t∈r.support,∑'q:Position s,D.term s (p s) t (r t) q:=by
  rw [D.expands p,D.expands r];simp only [sum_inner,inner_sum,(D.cosets ..).tsum_eq];rw [Finset.sum_comm]
theorem completion:(LinearMap.range D.shrink).topologicalClosure=⊤:=by
  apply top_unique;intro x _
  have lift (o:Orbit):lp.single 2 o (x o)∈LinearMap.range D.shrink:=by
    let v:D.space (rep o):=⟨(x o).val,(x o).property.1⟩
    refine ⟨D.basis (rep o) v,?_⟩;rw [D.shrunk];apply lp.ext;funext y;by_cases e:y=o
    · subst y;rw [D.at_orbit _ _ _ 1 (one_smul _ _),TraceSpace.U_one,lp.single_apply_self]
      exact (D.invariant _).orthogonalProjectionOnto_mem_subspace_eq_self _
    · rw [D.elsewhere _ _ (by rwa [cls_rep]),lp.single_apply_ne _ _ _ e]
  apply (LinearMap.range D.shrink).isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) x)
  exact Eventually.of_forall (fun a=>(LinearMap.range D.shrink).le_topologicalClosure ((LinearMap.range D.shrink).sum_mem (fun o _=>lift o)))
theorem network_rigging (p r:networks.Packets):inner ℂ (networks.shrink p) (networks.shrink r)=
    ∑s∈p.support,∑t∈r.support,∑'q:Position s,networks.term s (p s) t (r t) q:=networks.physical p r
#print axioms faithful
#print axioms network_rigging
#print axioms completion
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Graded.System
