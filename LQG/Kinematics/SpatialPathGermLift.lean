import LQG.Kinematics.SpatialGermIdentity
import LQG.Kinematics.AnchoredGroupTransport
/-! Exact one-sided geometric pullback of holonomy at every spatial
point of a carrier. Unlike independent per-edge declarations, these
germ conditions compose at moving breakpoints, also for orientation
reversals and for connections that are nowhere continuous. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def rel (z:Pin.Seed) (c:Track) (s t:ℝ):SU2:=(Pin.atParam z c s)⁻¹*Pin.atParam z c t
def par (F:Point→Point) (c d:Track) (r:ℝ):ℝ:=coord d (F (point c r))
structure Branch (F:Point→Point) (T:Pin.Seed→Pin.Seed) (c:Track) (r:ℝ) (s:Side) (d:Track) (t:Side):Prop where
  base:point d (par F c d r)=F (point c r)
  image:∀ᶠ q in germ s r,point d (par F c d q)=F (point c q)
  direction:Tendsto (par F c d) (germ s r) (germ t (par F c d r))
  transport:∀z:Pin.Seed,∀ᶠ q in germ s r,rel (T z) c r q=rel z d (par F c d r) (par F c d q)
def Local (F:Point→Point) (T:Pin.Seed→Pin.Seed):Prop:=∀ c r s,∃d t,Branch F T c r s d t
theorem identity_local:Local id id:=by
  intro c r s;refine ⟨c,s,?_⟩
  have p:par id c c=id:=funext (fun q=>coord_point c q)
  refine ⟨by rw [p];rfl,Eventually.of_forall (fun q=>by rw [p];rfl),by rw [p];exact tendsto_id,?_⟩
  intro z;exact Eventually.of_forall (fun q=>by rw [p];rfl)
theorem join_branch {F K:Point→Point} {T S:Pin.Seed→Pin.Seed} {c d e:Track} {r:ℝ} {i j k:Side}
    (b:Branch K S c r i d j) (a:Branch F T d (par K c d r) j e k):Branch (F ∘ K) (S ∘ T) c r i e k:=by
  have root:par F d e (par K c d r)=par (F ∘ K) c e r:=congrArg (fun v:Point=>coord e (F v)) b.base
  have tEq:((par F d e) ∘ (par K c d))=ᶠ[germ i r] par (F ∘ K) c e:=b.image.mono (fun q h=>congrArg (fun v:Point=>coord e (F v)) h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [←root,a.base,b.base];rfl
  · filter_upwards [b.direction.eventually a.image,b.image,tEq] with q ha hb hc
    rw [←hc];change point e (par F d e (par K c d q))=F (K (point c q));rw [ha,hb]
  · rw [←root];exact (a.direction.comp b.direction).congr' tEq
  · intro z;filter_upwards [b.transport (T z),b.direction.eventually (a.transport z),tEq] with q hb ha he
    exact hb.trans (ha.trans (congrArg₂ (rel z e) root he))
theorem local_comp {F K:Point→Point} {T S:Pin.Seed→Pin.Seed} (a:Local F T) (b:Local K S):Local (F ∘ K) (S ∘ T):=by
  intro c r i;obtain ⟨d,j,h⟩:=b c r i;obtain ⟨e,k,u⟩:=a d (par K c d r) j;exact ⟨e,k,join_branch h u⟩
#print axioms join_branch
#print axioms local_comp
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
