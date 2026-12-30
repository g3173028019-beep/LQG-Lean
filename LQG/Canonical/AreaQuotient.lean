import LQG.Canonical.RectangleAreaLimit

/-! Uniform-in-aspect-ratio SU(2) area normalization; the value of the whole
fundamental matrix, not just an iterated Taylor coefficient, is recovered. -/
namespace LQG.Canonical.Plaquette
open Filter Topology
noncomputable section

private theorem smooth_real_limit (f : Plane→ℝ) (hf : ContDiff ℝ 2 f) :
    Tendsto (fun p:Plane=>corners f p.1 p.2/(p.1*p.2)) (𝓝[nonzeroArea] (0,0))
      (𝓝 (deriv (fun s=>deriv (fun t=>f (s,t)) 0) 0)) := by
  let y : Plane→ℝ := fun p=>fderiv ℝ f p (0,1)
  let xy : Plane→ℝ := fun p=> fderiv ℝ (fderiv ℝ f) p (1,0) (0,1)
  have h1 := hf.differentiable (by norm_num)
  have h2 := hf.fderiv_right (m:=1) (by norm_num)
  have d2 := h2.differentiable (by norm_num)
  have dy : Differentiable ℝ y := d2.clm_apply (differentiable_const (0,1))
  have hy (a b : ℝ) : HasDerivAt (fun t=>f (a,t)) (y (a,b)) b := ySlice (h1 (a,b))
  have hxy (a b : ℝ) : HasDerivAt (fun s=>y (s,b)) (xy (a,b)) a := by
    have hh:=xSlice (dy (a,b))
    have eq : fderiv ℝ y (a,b) (1,0)=xy (a,b) := by
      unfold y xy; rw [fderiv_clm_apply (d2 (a,b)) (differentiableAt_const (0,1))]; simp
    rwa [eq] at hh
  have hC := (h2.fderiv_right (m:=0) (by norm_num)).continuous
  have hxyC : Continuous xy := (hC.clm_apply continuous_const).clm_apply continuous_const
  simp_rw [fun s => (hy s 0).deriv, (hxy 0 0).deriv]
  exact actual_rectangular_limit f y xy hy hxy hxyC.continuousAt

def areaQuotient (F : MField) (p : Plane) : M2 := (p.1*p.2)⁻¹ • (F p - 1)

/-- A real linear reading of *any* entry (in particular real or imaginary
part) has a simultaneous area limit controlled by the mixed jet. -/
theorem entry_real_limit (F : MField) (hF : SmoothM F) (K : M2)
    (hK : jet (fun s=>my F (s,0)) K 0)
    (hX : ∀ s, F (s,0)=1) (hY : ∀ t, F (0,t)=1)
    (L : ℂ→L[ℝ]ℝ) (i j : Fin 2) :
    Tendsto (fun p=> L (areaQuotient F p i j)) (𝓝[nonzeroArea] (0,0)) (𝓝 (L (K i j))) := by
  let f : Plane→ℝ := fun p=>L (F p i j)
  have h := smooth_real_limit f (L.contDiff.comp (hF i j))
  have inner (s : ℝ) : deriv (fun t=>f (s,t)) 0=L (my F (s,0) i j) :=
    (L.hasFDerivAt.comp_hasDerivAt 0 (jet_y hF (s,0) i j)).deriv
  have outer : deriv (fun s=>L (my F (s,0) i j)) 0 = L (K i j) :=
    (L.hasFDerivAt.comp_hasDerivAt 0 (hK i j)).deriv
  simp_rw [inner,outer] at h
  convert h using 1
  funext p
  simp only [areaQuotient,Matrix.smul_apply,Matrix.sub_apply,corners,f,hX,hY,map_smul,map_sub,smul_eq_mul]
  ring

theorem entry_complex_limit (F : MField) (hF : SmoothM F) (K : M2)
    (hK : jet (fun s=>my F (s,0)) K 0)
    (hX : ∀ s, F (s,0)=1) (hY : ∀ t, F (0,t)=1) (i j : Fin 2) :
    Tendsto (fun p=>areaQuotient F p i j) (𝓝[nonzeroArea] (0,0)) (𝓝 (K i j)) := by
  have H : Tendsto (fun p=>Complex.equivRealProdCLM (areaQuotient F p i j)) (𝓝[nonzeroArea] (0,0))
      (𝓝 (Complex.equivRealProdCLM (K i j))) :=
    (entry_real_limit F hF K hK hX hY Complex.reCLM i j).prodMk_nhds
      (entry_real_limit F hF K hK hX hY Complex.imCLM i j)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp H

#print axioms entry_complex_limit
end
end LQG.Canonical.Plaquette
