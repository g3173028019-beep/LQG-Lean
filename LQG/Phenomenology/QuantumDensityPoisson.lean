import LQG.Phenomenology.QuantumDensitySpectralMeasure
import LQG.Phenomenology.QuantumDensityPhysicalSheet

/-! # Ground-volume spectral law and the absorptive response
The actual Riesz probability measure of D supplies the spectral
variable s. For every real x and η>0 the negative imaginary part of
the *same* resolvent measured at e₀ equals its Poisson transform. -/
namespace LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def delta (x:ℝ):C(SpectralPoints,ℝ):=
  x • 1-(ContinuousMap.id ℝ).restrict (spectrum ℝ dimensionlessDensity)
def kernel (x η:ℝ)(h:0<η)(imag:Bool):C(SpectralPoints,ℝ):=
  ⟨fun s=>(if imag then η else x-(s:ℝ))/((x-(s:ℝ))^2+η^2),by
    have hd:∀s:SpectralPoints,(x-s)^2+η^2≠0:=fun _=>(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h)).ne'
    split <;> apply Continuous.div₀ _ _ hd <;> fun_prop⟩

theorem real_entry (f:C(SpectralPoints,ℝ)):(calculus f (eye 0) 0).im=0:=by
  have hs:IsSelfAdjoint (calculus f):=by
    change star (calculus f)=calculus f;rw [←map_star];rfl
  have hh:=(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).im_inner_self_apply (eye 0)
  rw [eye_inner] at hh;exact hh

theorem symb (x η:ℝ)(hη:0<η):
    delta x*kernel x η hη false+η • kernel x η hη true=1 ∧
      η • kernel x η hη false-delta x*kernel x η hη true=0:=by
  let u:=kernel x η hη false
  let v:=kernel x η hη true
  have ht (s:SpectralPoints):(x-(s:ℝ))^2+η^2≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne'
  have dx (s:SpectralPoints):delta x s=x-(s:ℝ):=by simp [delta]
  have h₁:delta x*u+η • v=1:=by
    ext s
    simp only [add_apply,mul_apply,smul_apply,one_apply,dx,smul_eq_mul]
    change (x-(s:ℝ))*((x-s)/((x-s)^2+η^2))+η*(η/((x-s)^2+η^2))=1
    field_simp [ht s]
  have h₂:η • u-delta x*v=0:=by
    ext s
    simp only [sub_apply,mul_apply,smul_apply,zero_apply,dx,smul_eq_mul]
    change η*((x-s)/((x-s)^2+η^2))-(x-(s:ℝ))*(η/((x-s)^2+η^2))=0;ring
  exact ⟨h₁,h₂⟩

theorem symb_calculus (x η:ℝ)(hη:0<η):
    calculus (delta x)*calculus (kernel x η hη false)+η • calculus (kernel x η hη true)=1 ∧
    η • calculus (kernel x η hη false)-calculus (delta x)*calculus (kernel x η hη true)=0:=by
  obtain ⟨h₁,h₂⟩:=symb x η hη
  have h:=congrArg (fun f:C(SpectralPoints,ℝ)=>calculus f) h₁
  have h':=congrArg (fun f:C(SpectralPoints,ℝ)=>calculus f) h₂
  simp only [map_add,map_sub,map_mul,map_smul,map_one,map_zero] at h h'
  exact ⟨h,h'⟩

theorem split_shift (x η:ℝ):algebraMap ℂ AlgebraD ((x:ℂ)+η*I)-dimensionlessDensity=calculus (delta x)+((η:ℂ)*I) • 1:=by
  have hh:calculus (delta x)=x • (1:AlgebraD)-dimensionlessDensity:=by
    unfold delta;rw [map_sub,map_smul,map_one,calculus_id]
  rw [map_add,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,hh,Complex.coe_smul];abel

theorem complex_identity (P U V:AlgebraD) (η:ℝ) (h₁':P*U+η • V=1)(h₂':η • U-P*V=0):
    (P+((η:ℂ)*I) • 1)*(U-I • V)=1:=by
  rw [add_mul,mul_sub,mul_sub,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,one_mul,Algebra.smul_mul_assoc,one_mul,smul_smul]
  rw [show (η:ℂ)*I*I= -η by rw [mul_assoc,Complex.I_mul_I];ring]
  simp only [neg_smul,sub_neg_eq_add]
  rw [show (η:ℂ)*I=I*(η:ℂ) by ring,←smul_smul,Complex.coe_smul,Complex.coe_smul]
  calc
    _=(P*U+η • V)+I • (η • U-P*V):=by rw [smul_sub];abel
    _=1:=by rw [h₁',h₂',smul_zero,add_zero]

theorem poisson_operator (x η:ℝ)(hη:0<η):
    resolvent dimensionlessDensity ((x:ℂ)+η*I)=calculus (kernel x η hη false)-I • calculus (kernel x η hη true):=by
  have hi:((x:ℂ)+η*I).im≠0:=by simpa using hη.ne'
  have hr:=nonreal_resolvent hi
  apply (spectrum.resolvent_eq_iff_mul_left_eq_one hr).mpr
  rw [split_shift]
  exact complex_identity _ _ _ η (symb_calculus x η hη).1 (symb_calculus x η hη).2

theorem poisson_entry (x η:ℝ)(hη:0<η):
    -(siteResponse ((x:ℂ)+η*I)).im=(calculus (kernel x η hη true) (eye 0) 0).re:=by
  let u:=kernel x η hη false
  let v:=kernel x η hη true
  have he:siteResponse ((x:ℂ)+η*I)=calculus u (eye 0) 0-I*calculus v (eye 0) 0:=by
    rw [siteResponse,poisson_operator x η hη];rfl
  rw [he,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,real_entry];ring

theorem poisson_law (x η:ℝ)(hη:0<η):
    -(siteResponse ((x:ℂ)+η*I)).im=∫s:SpectralPoints,η/((x-(s:ℝ))^2+η^2) ∂measure:=by
  exact (poisson_entry x η hη).trans (law_continuous (kernel x η hη true)).symm

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.poisson_law
