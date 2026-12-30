import LQG.Kinematics.AnalyticFiberShears
import LQG.Kinematics.NonredundantFlags
import Mathlib.Topology.Order.IntermediateValue
/-! The maximal subgroup of ambient homeomorphisms preserving this
precise global carrier atlas in both directions. Membership is a genuine
geometric condition on images of embedded carriers. The induced map on
each parameter line is derived from the ambient map; monotonicity (in
either orientation) and preservation of the actual compact subarc follow. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Symmetry
open PL Set
set_option backward.isDefEq.respectTransparency false
def Preserves (F:Point→Point):Prop:=∀j:Track,∃k,support k=F '' support j
theorem composition {F G:Point→Point} (f:Preserves F) (g:Preserves G):Preserves (F ∘ G):=by
  intro j;obtain ⟨k,b⟩:=g j;obtain ⟨l,c⟩:=f k;exact ⟨l,by rw [c,b,image_image] <;> rfl⟩
theorem identity:Preserves id:=fun j=>⟨j,(Set.image_id _).symm⟩
def group:Subgroup (Point≃ₜPoint) where
  carrier:={f|Preserves f ∧ Preserves f.symm}
  one_mem':=⟨identity,identity⟩
  mul_mem' {a b} ha hb:=⟨composition (F:=⇑a) (G:=⇑b) ha.1 hb.1,composition (F:=⇑b.symm) (G:=⇑a.symm) hb.2 ha.2⟩
  inv_mem' {a} ha:=⟨ha.2,ha.1⟩
abbrev G:=↥group
def dest (F:G) (j:Track):Track:=Classical.choose (F.property.1 j)
theorem dest_support (F:G) (j:Track):support (dest F j)=F.val '' support j:=Classical.choose_spec (F.property.1 j)
theorem dest_one (j:Track):dest 1 j=j:=by
  apply support_injective;rw [dest_support];exact image_id _
theorem dest_mul (F K:G) (j:Track):dest F (dest K j)=dest (F*K) j:=by
  apply support_injective;rw [dest_support,dest_support,dest_support,image_image];rfl
def param (F:G) (j:Track) (t:ℝ):ℝ:=coord (dest F j) (F.val (point j t))
theorem actual (F:G) (j:Track) (t:ℝ):point (dest F j) (param F j t)=F.val (point j t):=by
  have mem:F.val (point j t)∈support (dest F j):=by rw [dest_support];exact ⟨point j t,mem_range_self t,rfl⟩
  obtain ⟨u,e⟩:=mem;unfold param;rw [←e,coord_point]
def incident (F:G) (i:Inc):Inc:=(dest F i.1,param F i.1 i.2)
theorem incident_one (i:Inc):incident 1 i=i:=by
  obtain ⟨j,t⟩:=i;simp [incident,param,dest_one]
theorem incident_mul (F K:G) (i:Inc):incident F (incident K i)=incident (F*K) i:=by
  obtain ⟨j,t⟩:=i
  refine Prod.ext (dest_mul F K j) ?_
  change coord (dest F (dest K j)) (F.val (point (dest K j) (param K j t)))=coord (dest (F*K) j) ((F*K).val (point j t))
  rw [actual,dest_mul];rfl
def flagEquiv (F:G):Inc≃Inc where
  toFun:=incident F
  invFun:=incident F⁻¹
  left_inv i:=by rw [incident_mul,inv_mul_cancel,incident_one]
  right_inv i:=by rw [incident_mul,mul_inv_cancel,incident_one]
theorem point_cont (j:Track):Continuous (point j):=by
  cases j with
  | X c=>
    apply continuous_pi;intro i;fin_cases i
    · exact continuous_id
    · exact continuousOn_univ.mp c.ya.continuousOn
    · exact continuousOn_univ.mp c.za.continuousOn
  | Y x m b=>
    apply continuous_pi;intro i;fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact (continuous_const.mul continuous_id).add continuous_const
  | Z x y=>
    apply continuous_pi;intro i;fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
theorem coord_cont (j:Track):Continuous (coord j):=by cases j <;> exact continuous_apply _
theorem parameter_cont (F:G) (j:Track):Continuous (param F j):=(coord_cont _).comp (F.val.continuous.comp (point_cont j))
theorem parameter_inj (F:G) (j:Track):Function.Injective (param F j):=by
  intro s t eq;apply point_inj j;apply F.val.injective;rw [←actual F j s,←actual F j t,eq]
theorem oriented (F:G) (j:Track):StrictMono (param F j) ∨ StrictAnti (param F j):=
  (parameter_cont F j).strictMono_of_inj (parameter_inj F j)
theorem subarc (F:G) (j:Track) (s t:ℝ):
    param F j '' uIcc s t=uIcc (param F j s) (param F j t):=by
  apply Set.Subset.antisymm
  · rcases oriented F j with a|b;exact a.monotone.image_uIcc_subset;exact b.antitone.image_uIcc_subset
  · exact intermediate_value_uIcc (parameter_cont F j).continuousOn
#print axioms flagEquiv
#print axioms subarc
end LQG.Kinematics.Graph.Curved.Atlas.Symmetry
