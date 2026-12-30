import LQG.Continuum.EPRLNativeBivectorMatching

/-! Actual Lorentz simplicity of the original coherent bivector in
the real common frame: its action annihilates the true Gram timelike
normal X X†. This is the matrix form of the original incidence
simplicity equation, not an independently imposed bivector. -/
namespace LQG.Continuum.EPRLNativeBivectorSimplicity
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open Complex Matrix
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 200000

theorem actual_bloch_hermitian (x : Spinor) : (blochMatrix x)ᴴ=blochMatrix x := by
  have h : (rayMatrix x)ᴴ=rayMatrix x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rayMatrix,Matrix.conjTranspose_apply,Complex.star_def] <;> ring
  unfold blochMatrix
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,h]
  congr 2
  change conj ((2:ℂ)/(sizeSq x:ℂ))=(2:ℂ)/(sizeSq x:ℂ)
  rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←Complex.ofReal_div,Complex.conj_ofReal]

/-- Original Lorentz-adjoint simplicity, directly for the true
spin-weighted bivector transported from its coherent Pauli normal. -/
theorem actual_transported_bivector_simple (j : ℝ) (X : Frame) (x : Spinor) :
    let B:=actualTransportedBivector j X x
    let N:=boostGram X
    B*N+N*Bᴴ=0 := by
  dsimp only
  have hcancel : X⁻¹.val*X.val=(1:Mat2) := by
    change (X⁻¹*X).val=_
    simp
  have hcancelH : X.valᴴ*(X⁻¹.val)ᴴ=(1:Mat2) := by
    have h := congrArg Matrix.conjTranspose hcancel
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at h
  have h1 : actualTransportedBivector j X x*boostGram X=
      (Complex.I*(j:ℂ)) • (X.val*blochMatrix x*X.valᴴ) := by
    simp only [actualTransportedBivector,conjugate,boostGram,Matrix.smul_mul,Matrix.mul_assoc,
      hcancel,Matrix.one_mul,Matrix.mul_one]
    rw [← Matrix.mul_assoc X⁻¹.val X.val X.valᴴ,hcancel,Matrix.one_mul]
  have h2 : boostGram X*(actualTransportedBivector j X x)ᴴ=
      (-(Complex.I*(j:ℂ))) • (X.val*blochMatrix x*X.valᴴ) := by
    simp only [actualTransportedBivector,conjugate,boostGram,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,actual_bloch_hermitian,Matrix.mul_smul,Matrix.mul_assoc,
      hcancelH,Matrix.one_mul,Matrix.mul_one,Complex.star_def,map_mul,Complex.conj_I,
      Complex.conj_ofReal,neg_mul]
    rw [← Matrix.mul_assoc X.valᴴ X⁻¹.valᴴ (blochMatrix x*X.valᴴ),hcancelH,Matrix.one_mul]
  rw [h1,h2,neg_smul,add_neg_cancel]

#print axioms actual_bloch_hermitian
#print axioms actual_transported_bivector_simple
end
end LQG.Continuum.EPRLNativeBivectorSimplicity
