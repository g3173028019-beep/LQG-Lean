import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
/-! The genuine collar-coordinate of an embedded analytic germ,
including arbitrary high-order contact. Its nonstationary branches
each have exactly one transverse root at every sufficiently nearby
regular level on their side. Ordinary pinned Mathlib adapter. -/
open Set Filter
open scoped Topology
noncomputable section
namespace LQG.Kinematics.RealCollar
theorem germ_sign {f:ℝ→ℝ}(h:AnalyticAt ℝ f 0)
 (hn:¬ ∀ᶠ x in 𝓝 (0:ℝ), deriv f x=0):
 (∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv f x) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), deriv f x<0):=by
 obtain ⟨n,g,hg,h0,he⟩:=h.deriv.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
 have eq:=he.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 have xp:∀ᶠ x in 𝓝[>] (0:ℝ), 0<x:=self_mem_nhdsWithin
 rcases lt_or_gt_of_ne h0 with l|r
 · right
   have p:∀ᶠ x in 𝓝 (0:ℝ),g x<0:=hg.continuousAt.tendsto (Iio_mem_nhds l)
   filter_upwards [eq,xp,p.filter_mono nhdsWithin_le_nhds] with x e x0 gx
   simpa [e,smul_eq_mul] using mul_neg_of_pos_of_neg (pow_pos x0 n) gx
 · left
   have p:∀ᶠ x in 𝓝 (0:ℝ),0<g x:=hg.continuousAt.tendsto (Ioi_mem_nhds r)
   filter_upwards [eq,xp,p.filter_mono nhdsWithin_le_nhds] with x e x0 gx
   simpa [e,smul_eq_mul] using mul_pos (pow_pos x0 n) gx
theorem increasing_branch {f:ℝ→ℝ}{q:ℝ}(hq:0<q)(ct:ContinuousOn f (Icc 0 q))
 (pos:∀x∈Ioo 0 q, 0<deriv f x){t:ℝ}(ht:f 0<t ∧ t<f q):
 ∃! x:ℝ,x∈Ioo 0 q ∧ f x=t ∧ deriv f x≠0:=by
 have mon:=strictMonoOn_of_deriv_pos (convex_Icc 0 q) ct (by simpa [interior_Icc] using pos)
 obtain ⟨x,hx,hxt⟩:=intermediate_value_Icc hq.le ct ⟨ht.1.le,ht.2.le⟩
 have hi:x∈Ioo 0 q:=by
  constructor
  · exact lt_of_le_of_ne hx.1 (fun e=>by subst x;linarith [ht.1])
  · exact lt_of_le_of_ne hx.2 (fun e=>by subst x;linarith [ht.2])
 exact ⟨x,⟨hi,hxt,(pos x hi).ne'⟩,by
  rintro y ⟨hy,hyt,_⟩; exact mon.injOn ⟨hy.1.le,hy.2.le⟩ hx (hyt.trans hxt.symm)⟩
theorem decreasing_branch {f:ℝ→ℝ}{q:ℝ}(hq:0<q)(ct:ContinuousOn f (Icc 0 q))
 (neg:∀x∈Ioo 0 q, deriv f x<0){t:ℝ}(ht:f q<t ∧ t<f 0):
 ∃! x:ℝ,x∈Ioo 0 q ∧ f x=t ∧ deriv f x≠0:=by
 have mon:=strictAntiOn_of_deriv_neg (convex_Icc 0 q) ct (by simpa [interior_Icc] using neg)
 obtain ⟨x,hx,hxt⟩:=intermediate_value_Icc' hq.le ct ⟨ht.1.le,ht.2.le⟩
 have hi:x∈Ioo 0 q:=by
  constructor
  · exact lt_of_le_of_ne hx.1 (fun e=>by subst x;linarith [ht.2])
  · exact lt_of_le_of_ne hx.2 (fun e=>by subst x;linarith [ht.1])
 exact ⟨x,⟨hi,hxt,(neg x hi).ne⟩,by
  rintro y ⟨hy,hyt,_⟩; exact mon.injOn ⟨hy.1.le,hy.2.le⟩ hx (hyt.trans hxt.symm)⟩
end LQG.Kinematics.RealCollar
