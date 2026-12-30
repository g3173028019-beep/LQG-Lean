import LQG.Canonical.TransportSchwarz
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A rectangular mean-value theorem for arbitrary aspect ratio. It yields the
simultaneous, not just iterated, area limit. Only continuity of the mixed
derivative at the origin is used in the limiting step. -/
namespace LQG.Canonical.Plaquette
open Set Filter Topology
noncomputable section

def corners (f : Plane→ℝ) (s t : ℝ) := f (s,t)-f (0,t)-f (s,0)+f (0,0)
def nonzeroArea := {r : Plane | r.1 ≠ 0 ∧ r.2 ≠ 0}

private theorem atUnit (f f' : ℝ→ℝ) (h : ∀ t, HasDerivAt f (f' t) t) :
    ∃ u ∈ Ioo (0:ℝ) 1, f' u=f 1-f 0 := by
  have hs : Continuous f := continuous_iff_continuousAt.2 (fun t=>(h t).continuousAt)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hs.continuousOn (fun t _=>h t)
  exact ⟨u,hu,by simpa using he⟩

private theorem scaleParam (c t : ℝ) :
    HasDerivAt (fun r : ℝ=>r*c) c t := by simpa using (hasDerivAt_id t).mul_const c

theorem rectangle_mean (f y xy : Plane→ℝ)
    (hy : ∀ a b, HasDerivAt (fun v=>f (a,v)) (y (a,b)) b)
    (hxy : ∀ a b, HasDerivAt (fun u=>y (u,b)) (xy (a,b)) a) (s t : ℝ) :
    ∃ v ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1, corners f s t = s*t*xy (u*s,v*t) := by
  have hA (r : ℝ) : HasDerivAt (fun w=> f (s,w*t)-f (0,w*t))
      (y (s,r*t)*t-y (0,r*t)*t) r := by
    have h1 := (hy s (r*t)).comp r (scaleParam t r)
    have h2 := (hy 0 (r*t)).comp r (scaleParam t r)
    simpa only [Function.comp_def,Pi.sub_apply] using h1.fun_sub h2
  obtain ⟨v,hv,e1⟩ := atUnit _ _ hA
  have hB (r : ℝ) : HasDerivAt (fun w=>y (w*s,v*t)) (xy (r*s,v*t)*s) r := by
    have h := (hxy (r*s) (v*t)).comp r (scaleParam s r)
    simpa only [Function.comp_def] using h
  obtain ⟨u,hu,e2⟩ := atUnit _ _ hB
  simp only [one_mul,zero_mul] at e1 e2
  refine ⟨v,hv,u,hu,?_⟩
  unfold corners
  linear_combination -e1-t*e2

private theorem squeezed (a x : Plane→ℝ) (ha : ∀ p, a p ∈ Ioo (0:ℝ) 1)
    (hx : Tendsto x (𝓝 (0:Plane)) (𝓝 0)) :
    Tendsto (fun p=>a p*x p) (𝓝 (0:Plane)) (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun p=>‖x p‖)
  · intro p; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs,abs_of_pos (ha p).1]; exact (ha p).2.le)
  · simpa using hx.norm

theorem actual_rectangular_limit (f y xy : Plane→ℝ)
    (hy : ∀ a b, HasDerivAt (fun v=>f (a,v)) (y (a,b)) b)
    (hxy : ∀ a b, HasDerivAt (fun u=>y (u,b)) (xy (a,b)) a)
    (hc : ContinuousAt xy (0,0)) :
    Tendsto (fun p:Plane=> corners f p.1 p.2/(p.1*p.2)) (𝓝[nonzeroArea] (0,0)) (𝓝 (xy (0,0))) := by
  classical
  choose v hv u hu e using (fun p:Plane=>rectangle_mean f y xy hy hxy p.1 p.2)
  have tx := squeezed u Prod.fst hu (by simpa using (continuous_fst.tendsto (0:Plane)))
  have ty := squeezed v Prod.snd hv (by simpa using (continuous_snd.tendsto (0:Plane)))
  have h : Tendsto (fun p : Plane => xy (u p*p.1,v p*p.2)) (𝓝 (0,0)) (𝓝 (xy (0,0))) :=
    hc.tendsto.comp (tx.prodMk_nhds ty)
  apply Tendsto.congr' _ (h.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [e]; field_simp [hp.1,hp.2]

#print axioms rectangle_mean
#print axioms actual_rectangular_limit
end
end LQG.Canonical.Plaquette
