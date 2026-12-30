import LQG.Continuum.EPRLTetraShapeDifferential
/-! The reverse inclusion of the intrinsic-normal kernel: every
physical common squared-rod scaling is actually realized by
uniform dilation of the original nondegenerate tetrahedron. -/
noncomputable section
namespace LQG.Continuum.EPRLTetraShapeReconstruction
open Matrix LQG.Geometry.FluxTetrahedron Filter
open scoped Matrix Topology

theorem original_flux_scale (a:ℝ) (u v w:V) (i:Fin 4) :
    flux (a•u) (a•v) (a•w) i=a^2•flux u v w i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [flux,face,cross_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem original_gram_scale (a:ℝ) (u v w:V) (i j:Fin 4) :
    fluxGram (a•u) (a•v) (a•w) i j=a^4*fluxGram u v w i j := by
  unfold fluxGram
  rw [original_flux_scale,original_flux_scale,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem original_edge_scale (a:ℝ) (u v w:V) (k:Fin 6) :
    edgeSquare (a•u) (a•v) (a•w) k=a^2*edgeSquare u v w k := by
  have hr : rods (a•u) (a•v) (a•w) k=a•rods u v w k := by
    fin_cases k <;> simp [rods,smul_sub]
  unfold edgeSquare
  rw [hr,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem actual_dilation_kernel (u v w:V) (h:jac u v w≠0) (σ:ℝ) :
    ∃ du dv dw:V, (∀ i j,deriv (S u v w du dv dw i j) 0=0) ∧
      ∀ k,deriv (E u v w du dv dw k) 0=σ*E u v w du dv dw k 0 := by
  let a : ℝ→ℝ:=fun t=>1+t*(σ/2)
  have haa (x:V) (t:ℝ) : x+t•((σ/2)•x)=a t•x := by
    rw [smul_smul]
    simp [a,add_smul,one_smul]
  refine ⟨(σ/2)•u,(σ/2)•v,(σ/2)•w,?_ ,?_⟩
  · intro i j
    have hi:=fluxGram_diagonal_pos u v w h i
    have hj:=fluxGram_diagonal_pos u v w h j
    let b := Real.sqrt (fluxGram u v w i i*fluxGram u v w j j)
    have hb : 0<b := Real.sqrt_pos.2 (mul_pos hi hj)
    have ha : Continuous a := by unfold a; fun_prop
    have han : ∀ᶠ t in 𝓝 (0:ℝ),a t≠0 := ha.continuousAt.eventually_ne (by simp [a])
    have he : S u v w ((σ/2)•u) ((σ/2)•v) ((σ/2)•w) i j =ᶠ[𝓝 (0:ℝ)]
        (fun _=>fluxGram u v w i j/b) := by
      filter_upwards [han] with t ht
      unfold S G
      rw [haa u,haa v,haa w,original_gram_scale,original_gram_scale,original_gram_scale]
      have hc : 0≤(a t)^4 := by positivity
      have hs : Real.sqrt ((a t)^4*fluxGram u v w i i*((a t)^4*fluxGram u v w j j))=(a t)^4*b := by
        rw [show (a t)^4*fluxGram u v w i i*((a t)^4*fluxGram u v w j j)=
          ((a t)^4)^2*(fluxGram u v w i i*fluxGram u v w j j) by ring,
          Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]
      rw [hs]
      field_simp [pow_ne_zero 4 ht,hb.ne']
    rw [he.deriv_eq,deriv_const]
  · intro k
    have he : E u v w ((σ/2)•u) ((σ/2)•v) ((σ/2)•w) k=
        (fun t=> (a t)^2*edgeSquare u v w k) := by
      funext t
      unfold E
      rw [haa u,haa v,haa w,original_edge_scale]
    rw [he]
    have ha : HasDerivAt a (σ/2) 0 := by
      unfold a; simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (σ/2)).const_add 1
    have hE := ((ha.pow 2).mul_const (edgeSquare u v w k)).deriv
    change deriv (fun t=>a t^2*edgeSquare u v w k) 0=_ at hE
    rw [hE]
    simp [a] <;> ring_nf <;> simp

#print axioms actual_dilation_kernel
end LQG.Continuum.EPRLTetraShapeReconstruction
