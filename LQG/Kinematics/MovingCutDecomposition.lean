import LQG.Kinematics.GermChartGluing
/-! Finitely many *actual* carrier subarcs suffice for each pullback
holonomy even though the diffeomorphism may move every base or split
an original carrier. The certificate is finite and fixed before the
connection is sampled; distinct choices give the same SU(2) result. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
inductive Chain (F:Point→Point) (c:Track) : ℝ→ℝ→Type
  | nil (x:ℝ):Chain F c x x
  | arc (d:Track) {s t:ℝ} (image:∀r∈uIcc s t,On F c d r):Chain F c s t
  | join {s t u:ℝ} (left:Chain F c s t) (right:Chain F c t u):Chain F c s u
  | reverse {s t:ℝ} (path:Chain F c s t):Chain F c t s
def Chain.hol {F:Point→Point} {c:Track} {x y:ℝ} (p:Chain F c x y) (z:Pin.Seed):SU2:=match p with
  | .nil _=>1
  | @Chain.arc _ _ d s t _=>rel z d (par F c d s) (par F c d t)
  | .join l r=>l.hol z*r.hol z
  | .reverse w=>(w.hol z)⁻¹
theorem side_intervals {P:ℝ→Prop} {s:Side} {r:ℝ} (e:∀ᶠq in germ s r,P q):
    ∀ᶠq in germ s r,∀x∈uIcc r q,P x:=by
  obtain ⟨δ,pos,inc⟩:=Metric.mem_nhdsWithin_iff.mp e
  have b:Metric.ball r δ∈germ s r:=mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ pos)
  filter_upwards [b,show half s r∈germ s r from self_mem_nhdsWithin] with q hq sq
  intro x hx;apply inc
  have center:r∈Ioo (r-δ) (r+δ):=⟨by linarith,by linarith⟩
  rw [Real.ball_eq_Ioo] at hq ⊢
  refine ⟨(inferInstance : (Ioo (r-δ) (r+δ)).OrdConnected).uIcc_subset center hq hx,?_⟩
  cases s with
  | left=>change q≤r at sq;rw [uIcc_of_ge sq] at hx;exact hx.2
  | right=>change r≤q at sq;rw [uIcc_of_le sq] at hx;exact hx.1
theorem finite_chain (F:Point≃ₜPoint) (c:Track)
    (loc:∀r s,∃d,∀ᶠq in germ s r,On F c d q) (x y:ℝ):Nonempty (Chain F c x y):=by
  let reachable (q:ℝ):Prop:=Nonempty (Chain F c x q)
  have st (r:ℝ) (s:Side):∀ᶠq in germ s r,reachable q=reachable r:=by
    obtain ⟨d,h⟩:=loc r s;filter_upwards [side_intervals h] with q near
    let p:Chain F c r q:=.arc d near
    apply propext;constructor
    · rintro ⟨w⟩;exact ⟨w.join p.reverse⟩
    · rintro ⟨w⟩;exact ⟨w.join p⟩
  have lc:IsLocallyConstant reachable:=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr;intro r
    have both:∀ᶠq in 𝓝[Iic r] r ⊔ 𝓝[Ici r] r,reachable q=reachable r:=eventually_sup.mpr ⟨st r .left,st r .right⟩
    rwa [←nhdsWithin_union,Iic_union_Ici,nhdsWithin_univ] at both
  change reachable y;rw [←lc.apply_eq_of_preconnectedSpace x y];exact ⟨.nil x⟩
theorem Chain.exact_hol (F:Point≃ₜPoint) (A:Pin.Seed→Pin.Seed) (h:Local F A) (z:Pin.Seed)
    {c:Track} {x y:ℝ} (p:Chain F c x y):p.hol z=rel (A z) c x y:=by
  induction p with
  | nil=>simp [Chain.hol,rel]
  | arc d im=>exact (glue_interval F A h z c d im).symm
  | join l r hl hr=>dsimp [Chain.hol];rw [hl,hr];unfold rel;group
  | reverse p hp=>dsimp [Chain.hol];rw [hp];unfold rel;group
theorem local_T (F:spatial):Local F.val (T F):=by
  have e:(canonical F).val.1=F.val:=canonical_projects F;exact e ▸ (canonical F).property.1.path
def route (F:spatial) (c:Track) (s t:ℝ):Chain F.val c s t:=(finite_chain F.val c
  (fun r i=>by obtain ⟨d,_,e⟩:=local_T F c r i;exact ⟨d,e.image⟩) s t).some
theorem unique_route (F:spatial) {c:Track} {s t:ℝ} (a b:Chain F.val c s t) (z:Pin.Seed):a.hol z=b.hol z:=
  (a.exact_hol F.val (T F) (local_T F) z).trans (b.exact_hol F.val (T F) (local_T F) z).symm
#print axioms finite_chain
#print axioms Chain.exact_hol
#print axioms unique_route
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
