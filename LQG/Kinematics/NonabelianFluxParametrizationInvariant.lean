import LQG.Kinematics.FluxGermsUnderReparametrization
/-! On a genuine path transport (not arbitrary unrelated arc values),
a possibly reversing homeomorphic reparametrization intertwines the
complete nonabelian insertion at every contact of a compact interval. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux.Reparam
open Set
set_option backward.isDefEq.respectTransparency false
def clear (S:Level) (c:AnalyticCurve) (a d:ℝ):Prop:=∀x∈uIoo a d,x∉contacts S (c,a,d)
theorem swap_contact (S:Level) (c:AnalyticCurve) (a d x:ℝ):x∈contacts S (c,d,a) ↔ x∈contacts S (c,a,d):=by
  by_cases z:contained S c
  · simp [contacts,z]
  rw [is_contact z,is_contact z]
  change (x∈uIcc d a ∧ _) ↔ x∈uIcc a d ∧ _
  rw [uIcc_comm d a]
theorem flip (v:Seed) (c:AnalyticCurve) (a d:ℝ):connection v (arc c a d)=(connection v (arc c d a))⁻¹:=by simp [connection,arc,mul_inv_rev]
theorem link_either (S:Level) (h:PL.Point→SU2) (v:Seed) (c:AnalyticCurve) {a d:ℝ} (ad:a≠d) (ok:clear S c a d):
    all S h (connection v) (arc c a d)=factor S h c a d*connection v (arc c a d)*(factor S h c d a)⁻¹:=by
  rcases lt_or_gt_of_ne ad with lt|gt
  · exact link S h _ c lt (fun x hx=>ok x (Ioo_subset_uIoo hx)) (one_unit ..) (one_unit ..)
  have clear':∀x∈Ioo d a,x∉contacts S (c,d,a):=fun x hx hh=>ok x (Ioo_subset_uIoo' hx) ((swap_contact S c a d x).mp hh)
  calc all S h (connection v) (arc c a d)=(all S h (connection v) (arc c d a))⁻¹:=by
         rw [realizedAll];exact flip _ _ _ _
       _=factor S h c a d*connection v (arc c a d)*(factor S h c d a)⁻¹:=by
         rw [link S h _ c gt clear' (one_unit ..) (one_unit ..),flip v c a d];group
theorem carry_clear {S T:Level} {c b:AnalyticCurve} (r:ℝ≃ₜℝ) (h:∀x,height S c x=height T b (r x))
    {a d:ℝ} (ok:clear S c a d):clear T b (r a) (r d):=by
  intro y hy hzero;obtain ⟨x,rfl⟩:=r.surjective y
  exact ok x ((unordered r a x d).mp hy) ((contact_equiv r h a d x).mpr hzero)
theorem transport {S T:Level} {c b:AnalyticCurve} {h k:PL.Point→SU2} (r:ℝ≃ₜℝ)
    (hf:∀x,height S c x=height T b (r x)) (hk:∀x,h (aSite c x)=k (aSite b (r x)))
    (v w:Seed) (hol:∀s t,connection v (arc c s t)=connection w (arc b (r s) (r t))) (s t:ℝ):
    all S h (connection v) (arc c s t)=all T k (connection w) (arc b (r s) (r t)):=by
  let q:Request:=(c,s,t)
  apply compare_paths (f:=fun l u=>all S h (connection v) (arc c l u)) (g:=fun l u=>all T k (connection w) (arc b (r l) (r u)))
    (fun x y z=>join S h v c x y z) (fun x y z=>join T k w b (r x) (r y) (r z)) S q
  intro i
  let l:=site S q i.castSucc;let u:=site S q i.succ
  have lu:l<u:=(monotone_site S q) Fin.castSucc_lt_succ
  have ok:clear S c l u:=by
    intro x hx;apply adapted_cell S q i x;simpa [uIoo_of_lt lu,l,u] using hx
  change all S h (connection v) (arc c l u)=all T k (connection w) (arc b (r l) (r u))
  rw [link_either S h v c lu.ne ok,link_either T k w b (r.injective.ne lu.ne) (carry_clear r hf ok),factor_eq r hf hk l u,factor_eq r hf hk u l,hol]
#print axioms link_either
#print axioms transport
end LQG.Kinematics.Graph.Curved.Flux.Reparam
