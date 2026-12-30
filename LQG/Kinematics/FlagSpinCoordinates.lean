import LQG.Kinematics.FreshFlagIndependence
import LQG.Kinematics.PunctureHaarMean
/-! All finite magnetic decorations of actual carrier-point incidences.
The spin-zero vacuum is omitted exactly; different footprints therefore
give orthogonal functions even when the graphs share some flags. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory
open Spin (Label coefficient)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
instance:Zero Label:=⟨⟨0,0,0⟩⟩
abbrev Mode:=Inc→₀Label
abbrev BankH:=Lp ℂ 2 Fresh.P
def restrict (J:Finset Inc) (w:Fresh.Bank):J→SU2:=fun i=>w i.val
theorem finite_law (J:Finset Inc):MeasurePreserving (restrict J) Fresh.P (graphHaar J):=Interval.distinct_frames ⟨_,Subtype.val_injective⟩
def pull (J:Finset Inc):Space J→ₗᵢ[ℂ]BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (finite_law J)
def labels (J:Finset Inc) (m:Mode):J→Label:=fun i=>m i.val
def basis (m:Mode):BankH:=pull m.support (Spin.PW.state _ (labels _ m))
def value (m:Mode) (w:Fresh.Bank):ℂ:=(Real.sqrt (∏i∈m.support,((m i).twiceJ+1:ℝ)):ℂ)*(∏i∈m.support,coefficient (m i) (w i))
theorem represented (J:Finset Inc) (m:Mode) (sub:m.support⊆J):
    ⇑(pull J (Spin.PW.state _ (labels J m)))=ᵐ[Fresh.P] value m:=by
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
  rw [value,weight,vals,Finset.prod_coe_sort J (fun i:Inc=>((m i).twiceJ+1:ℝ)),Finset.prod_coe_sort J (fun i:Inc=>coefficient (m i) (w i))]
theorem rep (m:Mode):⇑(basis m)=ᵐ[Fresh.P] value m:=represented _ m (by rfl)
theorem common (J:Finset Inc) (m:Mode) (sub:m.support⊆J):basis m=pull J (Spin.PW.state _ (labels J m)):=Lp.ext ((rep m).trans (represented J m sub).symm)
theorem orthonormal:Orthonormal ℂ basis:=by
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
#print axioms common
#print axioms orthonormal
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

