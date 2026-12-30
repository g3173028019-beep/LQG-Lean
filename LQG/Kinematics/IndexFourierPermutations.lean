import LQG.Kinematics.FlagSpinCoordinates
import LQG.Kinematics.IntrinsicBipartiteNetworks
/-! Index-polymorphic finite-support Peter–Weyl coordinates, generalized
from this project's FlagSpinCoordinates. Every actual permutation of an
arbitrary index set induces an unweighted unitary permutation of these
normalized magnetic modes. Used with physical, chart-independent incidences. -/
noncomputable section
namespace LQG.Kinematics.Graph.IndexFourier
open PL MeasureTheory
open Spin (Label coefficient)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Mode (I:Type*):=I→₀Label
abbrev BankH (I:Type*):=Lp ℂ 2 (Infinite.edgeLaw I)
variable {I:Type*}
def restrict (J:Finset I) (w:I→SU2) (i:J):SU2:=w i.val
theorem finite_law (J:Finset I):MeasurePreserving (restrict J) (Infinite.edgeLaw I) (graphHaar J):=Interval.distinct_frames ⟨_,Subtype.val_injective⟩
def pull (J:Finset I):Space J→ₗᵢ[ℂ]BankH I:=Lp.compMeasurePreservingₗᵢ ℂ _ (finite_law J)
def labels (J:Finset I) (m:(Mode I)):J→Label:=fun i=>m i.val
def basis (m:(Mode I)):(BankH I):=pull m.support (Spin.PW.state _ (labels _ m))
def value (m:(Mode I)) (w:(I→SU2)):ℂ:=(Real.sqrt (∏i∈m.support,((m i).twiceJ+1:ℝ)):ℂ)*(∏i∈m.support,coefficient (m i) (w i))
theorem represented (J:Finset I) (m:(Mode I)) (sub:m.support⊆J):
    ⇑(pull J (Spin.PW.state _ (labels J m)))=ᵐ[(Infinite.edgeLaw I)] value m:=by
  let s:=labels J m
  let c:=Spin.PW.scale J s
  let f:=embed (Spin.PW.graphCoefficient J s)
  have x:=Lp.coeFn_compMeasurePreserving (c • f) (finite_law J)
  have y:=(finite_law J).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
  have z:=(finite_law J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar J) (Spin.PW.graphCoefficient J s))
  filter_upwards [x,y,z] with w hx hy hz
  change (pull J (c • f)) w=(c • f) (restrict J w) at hx
  change (c • f) (restrict J w)=c • f (restrict J w) at hy
  change f (restrict J w)=(∏i:J,coefficient (m i.val) (w i.val)) at hz
  change (pull J (c • f)) w=value m w
  rw [hx,hy,hz]
  have weight:(∏i∈m.support,((m i).twiceJ+1:ℝ))=∏i∈J,((m i).twiceJ+1:ℝ):=by
    apply Finset.prod_subset sub;intro i _ h;rw [Finsupp.notMem_support_iff.mp h];change (0:ℝ)+1=1;norm_num
  have vals:(∏i∈m.support,coefficient (m i) (w i))=∏i∈J,coefficient (m i) (w i):=by
    apply Finset.prod_subset sub;intro i _ h;rw [Finsupp.notMem_support_iff.mp h];exact Surface.scalar_spin_zero _ rfl _
  change (Real.sqrt (∏i:J,((m i.val).twiceJ+1:ℝ)):ℂ)*(∏i:J,coefficient (m i.val) (w i.val))=_
  rw [value,weight,vals,Finset.prod_coe_sort J (fun i:I=>((m i).twiceJ+1:ℝ)),Finset.prod_coe_sort J (fun i:I=>coefficient (m i) (w i))]
theorem rep (m:(Mode I)):⇑(basis m)=ᵐ[(Infinite.edgeLaw I)] value m:=represented _ m (by rfl)
theorem common (J:Finset I) (m:(Mode I)) (sub:m.support⊆J):basis m=pull J (Spin.PW.state _ (labels J m)):=Lp.ext ((rep m).trans (represented J m sub).symm)
theorem orthonormal:Orthonormal ℂ (basis (I:=I)):=by
  rw [orthonormal_iff_ite];intro m n;let J:=m.support∪n.support
  have a:m.support⊆J:=Finset.subset_union_left
  have b:n.support⊆J:=Finset.subset_union_right
  have eq:labels J m=labels J n ↔ m=n:=by
    constructor
    · intro h;ext i;by_cases v:i∈J
      · exact congrFun h ⟨i,v⟩
      · rw [Finsupp.notMem_support_iff.mp (fun e=>v (a e)),Finsupp.notMem_support_iff.mp (fun e=>v (b e))]
    · rintro rfl;rfl
  rw [common J m a,common J n b,(pull J).inner_map_map,(orthonormal_iff_ite.mp (Spin.PW.state_orthonormal J))];simp only [eq]

def extend (J:Finset I) (s:J→Label):Mode I:=Finsupp.onFinset J (fun i=>if h:i∈J then s ⟨i,h⟩ else 0) (by intro i h;by_contra n;simp [n] at h)
theorem chart (J:Finset I) (s:J→Label):pull J (Spin.PW.state _ s)=basis (extend J s):=by
  rw [common J (extend J s) (show (extend J s).support⊆J from Finsupp.support_onFinset_subset)]
  have e:labels J (extend J s)=s:=by funext i;change (if h:i.val∈J then s ⟨i.val,h⟩ else 0)=s i;simp only [dite_eq_left i.property]
  rw [e]
def move (e:I≃I) (m:Mode I):Mode I:=m.embDomain e.toEmbedding
theorem move_at (e:I≃I) (m:Mode I) (i:I):move e m (e i)=m i:=Finsupp.embDomain_apply_self _ m i
def U (e:I≃I):BankH I→ₗᵢ[ℂ]BankH I:=Lp.compMeasurePreservingₗᵢ ℂ _ (Cubic.reindex e.toEmbedding)
theorem permutation (e:I≃I) (m:Mode I):U e (basis m)=basis (move e m):=by
  let p:=Cubic.reindex e.toEmbedding
  apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving (basis m) p,p.quasiMeasurePreserving.ae_eq_comp (rep m),rep (move e m)] with w hx hy hz
  refine hx.trans (hy.trans (Eq.trans ?_ hz.symm))
  change value m (fun i=>w (e i))=value (Finsupp.embDomain e.toEmbedding m) w
  simp only [value,Finsupp.support_embDomain,Finset.prod_map,Finsupp.embDomain_apply_self];rfl
#print axioms orthonormal
#print axioms chart
#print axioms permutation
end LQG.Kinematics.Graph.IndexFourier
