import LQG.Canonical.HypersurfaceFrame

/-! Frechet derivative of the actual normalized Hodge normal when the
slice's basis vectors move. Raising the physical one-form by the inverse
induced metric is concluded from its projections, not prescribed. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix Filter Topology
noncomputable section

theorem eta_jet {u v:ℝ→V} {du dv:V} {t:ℝ}
    (hu:HasDerivAt u du t) (hv:HasDerivAt v dv t) :
    HasDerivAt (fun s=>eta (u s) (v s)) (eta du (v t)+eta (u t) dv) t := by
  have term (i:Idx):= (hasDerivAt_pi.mp hu i).fun_mul (hasDerivAt_pi.mp hv i)
  have h:=(((term 0).neg.fun_add (term 1)).fun_add (term 2)).fun_add (term 3)
  exact h.congr_deriv (by simp [eta];ring)

theorem orthogonal_jet {U:ℝ→Frame} {e de:Frame} {t:ℝ} (hU:HasDerivAt U de t)
    (hval:U t=e) (h:timeLike e) :
    eta (normal e) (fderiv ℝ normal e de)=0 ∧
    ∀ i,eta (e i) (fderiv ℝ normal e de) = -eta (normal e) (de i) := by
  have d : HasDerivAt (fun s=>normal (U s)) (fderiv ℝ normal e de) t := by
    obtain rfl:=hval
    exact (normal_diff h).hasFDerivAt.comp_hasDerivAt t hU
  have localT : ∀ᶠ s in 𝓝 t,timeLike (U s) :=
    hU.continuousAt.preimage_mem_nhds (region_open.mem_nhds (show timeLike (U t) from hval.symm ▸ h))
  have eq : (fun s=>eta (normal (U s)) (normal (U s)))=ᶠ[𝓝 t] (fun _=>(-1:ℝ)) :=
    localT.mono fun s hs=>unit (U s) hs
  have d0 := ((eta_jet d d).congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const t (-1:ℝ))
  rw [hval,eta_symm (fderiv ℝ normal e de)] at d0
  refine ⟨by linarith,?_⟩
  intro i
  have ht : (fun s=>eta (normal (U s)) (U s i))=(fun _=>(0:ℝ)) := funext fun s=>orth (U s) i
  have di := eta_jet d (hasDerivAt_pi.mp hU i)
  rw [ht] at di
  have z := di.unique (hasDerivAt_const t (0:ℝ))
  rw [hval,eta_symm (fderiv ℝ normal e de)] at z
  linarith

theorem normal_gradient {e:Frame} (he:timeLike e) (de:Frame) :
    fderiv ℝ normal e de=liftCovector e (fun i=>-eta (normal e) (de i)) := by
  have line : HasDerivAt (fun t:ℝ=>e+t • de) de 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) e).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const de)
  have ⟨hn,hp⟩:=orthogonal_jet (e:=e) line (by simp) he
  apply separate he
  · rw [hn, liftCovector,pair_normal]
  · intro i; rw [hp,dual_pair he]

#print axioms normal_gradient
end
end LQG.Canonical.Hypersurface
