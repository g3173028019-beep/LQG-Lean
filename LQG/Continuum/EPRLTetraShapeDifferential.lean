import LQG.Continuum.EPRLTetraShapeReconstruction

/-! Actual intrinsic four-normal shape differential and six squared
rod differential at a nondegenerate spacelike tetrahedron. The full
normalized normal Gram is gauge invariant, so the argument applies
to the genuine normal quotient by simultaneous compact rotation. -/
noncomputable section
namespace LQG.Continuum.EPRLTetraShapeReconstruction
open Matrix LQG.Geometry.FluxTetrahedron
open scoped Matrix BigOperators
set_option maxHeartbeats 300000

variable (u v w du dv dw:V)
def G (i j:Fin 4) (t:ℝ) := fluxGram (u+t•du) (v+t•dv) (w+t•dw) i j
def E (k:Fin 6) (t:ℝ) := edgeSquare (u+t•du) (v+t•dv) (w+t•dw) k
def T (t:ℝ) := triple (u+t•du) (v+t•dv) (w+t•dw)
def S (i j:Fin 4) (t:ℝ) := G u v w du dv dw i j t /
  Real.sqrt (G u v w du dv dw i i t * G u v w du dv dw j j t)
def A (i:Fin 4) (t:ℝ) := Real.sqrt (G u v w du dv dw i i t)

theorem G_deriv (i j:Fin 4) : HasDerivAt (G u v w du dv dw i j)
    (deriv (G u v w du dv dw i j) 0) 0 := by
  apply DifferentiableAt.hasDerivAt
  unfold G
  fin_cases i <;> fin_cases j <;>
    simp [G,fluxGram,flux,face,cross_apply,vec3_dotProduct,Pi.smul_apply,Pi.add_apply,
      Matrix.vecHead,Matrix.vecTail,smul_eq_mul] <;> fun_prop

theorem E_deriv (k:Fin 6) : HasDerivAt (E u v w du dv dw k)
    (deriv (E u v w du dv dw k) 0) 0 := by
  apply DifferentiableAt.hasDerivAt
  unfold E
  fin_cases k <;> simp [E,edgeSquare,rods,vec3_dotProduct,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> fun_prop

theorem T_deriv : HasDerivAt (T u v w du dv dw)
    (deriv (T u v w du dv dw) 0) 0 := by
  apply DifferentiableAt.hasDerivAt
  unfold T
  simp [T,triple,jac,cross_apply,vec3_dotProduct,Pi.smul_apply,Pi.add_apply,
    Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  fun_prop

theorem G_zero (i j:Fin 4) : G u v w du dv dw i j 0=fluxGram u v w i j := by simp [G]
theorem E_zero (k:Fin 6) : E u v w du dv dw k 0=edgeSquare u v w k := by simp [E]
theorem T_zero : T u v w du dv dw 0=triple u v w := by simp [T]

def relativeArea (i:Fin 4) := deriv (G u v w du dv dw i i) 0/(2*G u v w du dv dw i i 0)

theorem normalized_gram_deriv (h:jac u v w≠0) (i j:Fin 4) :
    HasDerivAt (S u v w du dv dw i j)
      ((deriv (G u v w du dv dw i j) 0 -
         (relativeArea u v w du dv dw i+relativeArea u v w du dv dw j)*G u v w du dv dw i j 0) /
       Real.sqrt (G u v w du dv dw i i 0*G u v w du dv dw j j 0)) 0 := by
  have hi : 0<G u v w du dv dw i i 0 := by change 0<G u v w du dv dw i i 0; rw [G_zero]; exact fluxGram_diagonal_pos u v w h i
  have hj : 0<G u v w du dv dw j j 0 := by change 0<G u v w du dv dw j j 0; rw [G_zero]; exact fluxGram_diagonal_pos u v w h j
  have hh := LQG.Continuum.EPRLNativeMetricDifferential.normalized_scalar_gram_deriv
    (G_deriv u v w du dv dw i i) (G_deriv u v w du dv dw j j)
    (G_deriv u v w du dv dw i j) hi hj
  convert hh using 1
  · rfl
  · unfold relativeArea
    field_simp [hi.ne',hj.ne',(Real.sqrt_pos.2 (mul_pos hi hj)).ne'] <;> ring

/-- Zero differential of the actual intrinsic normal Gram forces every
physical face area to have one common relative derivative by closure. -/
theorem normalized_shape_gram_scale (h:jac u v w≠0)
    (hshape:∀ i j,deriv (S u v w du dv dw i j) 0=0) :
    ∃ σ:ℝ, (∀ i,relativeArea u v w du dv dw i=σ) ∧
      ∀ i j,deriv (G u v w du dv dw i j) 0=2*σ*G u v w du dv dw i j 0 := by
  let r := relativeArea u v w du dv dw
  let g := G u v w du dv dw
  have he (i j:Fin 4) : deriv (g i j) 0=(r i+r j)*g i j 0 := by
    have hh := (normalized_gram_deriv u v w du dv dw h i j).deriv
    rw [hshape i j] at hh
    have hi : 0<g i i 0 := by change 0<G u v w du dv dw i i 0; rw [G_zero]; exact fluxGram_diagonal_pos u v w h i
    have hj : 0<g j j 0 := by change 0<G u v w du dv dw j j 0; rw [G_zero]; exact fluxGram_diagonal_pos u v w h j
    change 0=(deriv (g i j) 0-(r i+r j)*g i j 0)/Real.sqrt (g i i 0*g j j 0) at hh
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (Real.sqrt_pos.2 (mul_pos hi hj)).ne')
  have hrow (i:Fin 4) : (∑ j:Fin 4,deriv (g i j) 0)=0 := by
    have hd : HasDerivAt (fun t=>∑ j:Fin 4,g i j t) (∑ j:Fin 4,deriv (g i j) 0) 0 :=
      HasDerivAt.fun_sum (fun j _=>G_deriv u v w du dv dw i j)
    have hz : (fun t=>∑ j:Fin 4,g i j t)=(fun _=>0) := by
      funext t
      exact fluxGram_row _ _ _ i
    rw [hz] at hd
    simpa using hd.deriv.symm
  have hrel (i:Fin 4) : (∑ j:Fin 4,r j*fluxGram u v w i j)=0 := by
    have hh:=hrow i
    simp_rw [he,show ∀ j:Fin 4,g i j 0=fluxGram u v w i j from G_zero u v w du dv dw i,
      add_mul,Finset.sum_add_distrib,←Finset.mul_sum,fluxGram_row,mul_zero,zero_add] at hh
    exact hh
  have hc := null_face_gram u v w h r hrel
  refine ⟨r 3,hc,?_⟩
  intro i j
  rw [he,hc i,hc j]
  ring

/-- Exact shape reconstruction on genuine affine rod variations.
The scale factor is obtained from the four physical area derivatives,
not assumed via a coordinate-rank certificate. -/
theorem true_shape_differential_kernel (h:jac u v w≠0)
    (hshape:∀ i j,deriv (S u v w du dv dw i j) 0=0) :
    ∃ σ:ℝ, (∀ i,relativeArea u v w du dv dw i=σ) ∧
      ∀ k,deriv (E u v w du dv dw k) 0=σ*E u v w du dv dw k 0 := by
  obtain ⟨σ,hr,hg⟩:=normalized_shape_gram_scale u v w du dv dw h hshape
  let g := G u v w du dv dw
  let e := E u v w du dv dw
  let τ := T u v w du dv dw
  have hd (i j:Fin 4) : HasDerivAt (g i j) (2*σ*g i j 0) 0 := by
    rw [←hg i j]; exact G_deriv u v w du dv dw i j
  have hτ : 0<τ 0 := by change 0<T u v w du dv dw 0; rw [T_zero]; exact div_pos (sq_pos_of_ne_zero h) (by norm_num)
  have hh := (((hd 0 0).mul (((hd 1 1).mul (hd 2 2)).sub ((hd 1 2).mul (hd 1 2)))).sub
     ((hd 0 1).mul (((hd 0 1).mul (hd 2 2)).sub ((hd 0 2).mul (hd 1 2))))).add
     ((hd 0 2).mul (((hd 0 1).mul (hd 1 2)).sub ((hd 1 1).mul (hd 0 2))))
  have hdet (t:ℝ) : g 0 0 t*(g 1 1 t*g 2 2 t-g 1 2 t*g 1 2 t)-
      g 0 1 t*(g 0 1 t*g 2 2 t-g 0 2 t*g 1 2 t)+
      g 0 2 t*(g 0 1 t*g 1 2 t-g 1 1 t*g 0 2 t)=τ t*τ t := by
    simpa only [g,τ,G,T,gramDet,pow_two] using gramDet_triple (u+t•du) (v+t•dv) (w+t•dw)
  have hDet : HasDerivAt (fun t=>τ t*τ t) (6*σ*(τ 0)^2) 0 := by
    convert hh using 1
    · funext t; exact (hdet t).symm
    · rw [pow_two,←hdet 0]
      simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
      ring
  have ht := (T_deriv u v w du dv dw).mul (T_deriv u v w du dv dw)
  have htEq := hDet.deriv.symm.trans ht.deriv
  change 6*σ*(τ 0)^2=deriv τ 0*τ 0+τ 0*deriv τ 0 at htEq
  have hτ' : deriv τ 0=3*σ*τ 0 := by
    apply (mul_right_cancel₀ hτ.ne')
    nlinarith only [htEq]
  refine ⟨σ,hr,?_⟩
  intro k
  let i:Fin 4 := (endpoints k).1
  let j:Fin 4 := (endpoints k).2
  have hm := (((hd i i).mul (hd j j)).sub ((hd i j).mul (hd i j))).const_mul 2
  have hminor (t:ℝ) : 2*(g i i t*g j j t-g i j t*g i j t)=τ t*e k t := by
    simpa only [g,e,τ,G,E,T,i,j,pow_two] using edge_minor (u+t•du) (v+t•dv) (w+t•dw) k
  have hM : HasDerivAt (fun t=>τ t*e k t) (4*σ*(τ 0*e k 0)) 0 := by
    convert hm using 1
    · funext t; exact (hminor t).symm
    · rw [←hminor 0]
      ring
  have he' := (T_deriv u v w du dv dw).mul (E_deriv u v w du dv dw k)
  have heEq := hM.deriv.symm.trans he'.deriv
  change 4*σ*(τ 0*e k 0)=deriv τ 0*e k 0+τ 0*deriv (e k) 0 at heEq
  rw [hτ'] at heEq
  apply (mul_left_cancel₀ hτ.ne')
  nlinarith only [heEq]

/-- Fix the physical areas as well as the normalized normals. Even one
of the four nonzero physical area differentials fixes their common
scale, so all six true metric-edge differential values coincide. -/
theorem actual_area_shape_fixed_rods (h:jac u v w≠0)
    (hshape:∀ i j,deriv (S u v w du dv dw i j) 0=0)
    (ha:∃ i,deriv (A u v w du dv dw i) 0=0) :
    ∀ k,deriv (E u v w du dv dw k) 0=0 := by
  obtain ⟨σ,hr,he⟩:=true_shape_differential_kernel u v w du dv dw h hshape
  obtain ⟨i,hi⟩:=ha
  have hg : 0<G u v w du dv dw i i 0 := by rw [G_zero];exact fluxGram_diagonal_pos u v w h i
  have hh:=((G_deriv u v w du dv dw i i).sqrt hg.ne').deriv
  change deriv (A u v w du dv dw i) 0=_ at hh
  rw [hi] at hh
  have hd : deriv (G u v w du dv dw i i) 0=0 :=
    (div_eq_zero_iff.mp hh.symm).resolve_right (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hg).ne')
  have hσ:=hr i
  simp only [relativeArea,hd,zero_div] at hσ
  intro k
  rw [he,hσ.symm,zero_mul]

#print axioms normalized_gram_deriv
#print axioms true_shape_differential_kernel
#print axioms actual_area_shape_fixed_rods
end LQG.Continuum.EPRLTetraShapeReconstruction
