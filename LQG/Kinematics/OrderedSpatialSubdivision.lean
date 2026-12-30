import LQG.Kinematics.MovingCutDecomposition
/-! Existence of finite ordered subdivisions with no virtual
backtracking: every source interval actually splits into successive
intervals whose entire spatial images each lie on a single carrier.
Local endpoint covariance did not assume any finite subdivision. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
inductive OrderedPath (F:Point→Point) (c:Track):ℝ→ℝ→Type
  | refl (a:ℝ):OrderedPath F c a a
  | single (d:Track) {a b:ℝ} (dir:a<b) (lying:∀t∈Icc a b,On F c d t):OrderedPath F c a b
  | glue {a b e:ℝ} (left:OrderedPath F c a b) (right:OrderedPath F c b e):OrderedPath F c a e
theorem OrderedPath.dir {F c a b} (p:OrderedPath F c a b):a≤b:=by
  induction p with | refl=>exact le_rfl | single d h _=>exact h.le | glue l r hl hr=>exact hl.trans hr
theorem go_cell {F c d} {s t:ℝ} (order:s≤t) (h:∀x∈uIcc s t,On F c d x):Nonempty (OrderedPath F c s t):=by
  rcases lt_or_eq_of_le order with lt|eq
  · exact ⟨.single d lt (fun x hx=>h x (mem_uIcc_of_le hx.1 hx.2))⟩
  · subst t;exact ⟨.refl s⟩
theorem OrderedPath.prefix {F c a b} (p:OrderedPath F c a b) {t} (h:t∈Icc a b):Nonempty (OrderedPath F c a t):=by
  induction p with
  | refl r=>have eq:t=r:=le_antisymm h.2 h.1;subst t;exact ⟨.refl r⟩
  | @single d a b dir im=>
    apply go_cell h.1;intro r hr;rw [uIcc_of_le h.1] at hr;exact im r ⟨hr.1,hr.2.trans h.2⟩
  | @glue a m b l r hl hr=>
    rcases le_total t m with lt|rt
    · exact hl ⟨h.1,lt⟩
    · obtain ⟨w⟩:=hr ⟨rt,h.2⟩;exact ⟨l.glue w⟩
theorem ordered_subdivision (F:Point≃ₜPoint) (c:Track)
    (loc:∀r s,∃d,∀ᶠq in germ s r,On F c d q) (a b:ℝ) (dir:a≤b):Nonempty (OrderedPath F c a b):=by
  let S:=Ici a
  let reachable (t:ℝ):Prop:=Nonempty (OrderedPath F c a t)
  have compare (x y:ℝ) (hx:a≤x) (hy:a≤y) (d:Track) (im:∀t∈uIcc x y,On F c d t):reachable y=reachable x:=by
    apply propext;rcases le_total x y with xy|yx
    · obtain ⟨w⟩:=go_cell xy im;exact ⟨fun ⟨v⟩=>v.prefix ⟨hx,xy⟩,fun ⟨v⟩=>⟨v.glue w⟩⟩
    · rw [uIcc_comm] at im;obtain ⟨w⟩:=go_cell yx im;exact ⟨fun ⟨v⟩=>⟨v.glue w⟩,fun ⟨v⟩=>v.prefix ⟨hy,yx⟩⟩
  have each (r:S) (s:Side):∀ᶠq in germ s r.val,q∈S→ reachable q=reachable r.val:=by
    obtain ⟨d,h⟩:=loc r.val s;exact (side_intervals h).mono (fun q hq hS=>compare r.val q r.property hS d hq)
  have lc:IsLocallyConstant (fun v:S=>reachable v.val):=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr;intro r
    have all:∀ᶠq in 𝓝[Iic r.val] r.val ⊔ 𝓝[Ici r.val] r.val,q∈S→ reachable q=reachable r.val:=
      eventually_sup.mpr ⟨each r .left,each r .right⟩
    rw [←nhdsWithin_union,Iic_union_Ici,nhdsWithin_univ] at all
    exact (continuous_subtypeVal.continuousAt.tendsto.eventually all).mono (fun q eq=>eq q.property)
  let _ : PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have e:reachable a=reachable b:=lc.apply_eq_of_preconnectedSpace ⟨a,show a≤a from le_rfl⟩ ⟨b,dir⟩
  change reachable b;rw [←e];exact ⟨.refl a⟩
def orderedRoute (F:spatial) (c:Track) {s t:ℝ} (dir:s≤t):OrderedPath F.val c s t:=
  (ordered_subdivision F.val c (fun r i=>by obtain ⟨d,_,e⟩:=local_T F c r i;exact ⟨d,e.image⟩) s t dir).some
#print axioms OrderedPath.prefix
#print axioms ordered_subdivision
#print axioms orderedRoute
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
