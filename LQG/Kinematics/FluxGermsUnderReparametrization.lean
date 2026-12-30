import LQG.Kinematics.IntrinsicNonabelianFluxUnitaries
/-! Surface-germ signs and isolated contacts are independent of
orientation, origin, or speed of the auxiliary real parameter. Unlike
coordinate-only naturality, this also covers orientation reversal. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux.Reparam
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {S T:Level} {c b:AnalyticCurve} (r:ℝ≃ₜℝ)
theorem unordered (a x d:ℝ):r x∈uIoo (r a) (r d) ↔ x∈uIoo a d:=by
  simp only [uIoo_eq_union,mem_union,mem_Ioo]
  rcases r.continuous.strictMono_of_inj r.injective with m|m
  · simp only [m.lt_iff_lt]
  · simp only [m.lt_iff_gt];tauto
theorem on_interval (a d:ℝ):r '' uIoo a d=uIoo (r a) (r d):=by
  ext y;obtain ⟨x,rfl⟩:=r.surjective y
  rw [r.injective.mem_set_image,unordered]
theorem directed_filter (a d:ℝ):Filter.map r (𝓝[uIoo a d] a)=𝓝[uIoo (r a) (r d)] (r a):=by
  rw [r.isEmbedding.map_nhdsWithin_eq,on_interval]
theorem contained_iff (h:∀x,height S c x=height T b (r x)):contained S c ↔ contained T b:=by
  constructor
  · intro e;funext y;obtain ⟨x,rfl⟩:=r.surjective y;exact (h x).symm.trans (congrFun e x)
  · intro e;funext x;exact (h x).trans (congrFun e (r x))
theorem active_iff_dir (L:Level) (k:AnalyticCurve) (p t:ℝ):
    active L p (k,t) ↔ ¬contained L k ∧ height L k p=0 ∧ p≠t ∧ ∀ᶠ x in 𝓝[uIoo p t] p,0<height L k x:=by
  rcases lt_trichotomy p t with lt|eq|gt
  · simp [active,lt,lt.asymm,lt.ne,plusRight,uIoo_of_lt lt,nhdsWithin_Ioo_eq_nhdsGT lt]
  · subst t;simp [active]
  · simp [active,gt,gt.asymm,gt.ne',plusLeft,uIoo_of_gt gt,nhdsWithin_Ioo_eq_nhdsLT gt]
theorem active_iff (h:∀x,height S c x=height T b (r x)) (p t:ℝ):
    active S p (c,t) ↔ active T (r p) (b,r t):=by
  rw [active_iff_dir,active_iff_dir,←contained_iff r h,h p,←directed_filter]
  simp only [Ne, r.injective.eq_iff,Filter.eventually_map,h]
theorem factor_eq {v w:PL.Point→SU2} (hf:∀x,height S c x=height T b (r x))
    (hv:∀x,v (aSite c x)=w (aSite b (r x))) (p t:ℝ):factor S v c p t=factor T w b (r p) (r t):=by
  by_cases a:active S p (c,t)
  · simp only [factor,if_pos a,if_pos ((active_iff r hf p t).mp a),hv]
  · simp only [factor,if_neg a,if_neg (fun b=>a ((active_iff r hf p t).mpr b))]
theorem contact_equiv (h:∀x,height S c x=height T b (r x)) (a d x:ℝ):
    x∈contacts S (c,a,d) ↔ r x∈contacts T (b,r a,r d):=by
  by_cases ct:contained S c
  · simp [contacts,ct,(contained_iff r h).mp ct]
  have ct':¬contained T b:=fun z=>ct ((contained_iff r h).mpr z)
  rw [is_contact ct,is_contact ct',h x]
  change (x∈uIcc a d ∧ _) ↔ r x∈uIcc (r a) (r d) ∧ _
  simp only [mem_uIcc]
  rcases r.continuous.strictMono_of_inj r.injective with m|m
  · simp only [m.le_iff_le]
  · simp only [m.le_iff_ge];tauto
#print axioms active_iff
#print axioms factor_eq
#print axioms contact_equiv
end LQG.Kinematics.Graph.Curved.Flux.Reparam
