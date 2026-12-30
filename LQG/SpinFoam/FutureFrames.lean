import LQG.SpinFoam.HermitianNormals
import LQG.SpinFoam.BenchmarkGeometry

/-! Construct a genuine spin frame, rather than assigning a normal in a
separate coordinate type. Hermitian determinant is the Lorentz length;
the 2×2 Cayley-Hamilton identity gives a closed-form square root of every
unit future Hermitian normal. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate Matrix
noncomputable section

def hermitianFour (N : Benchmark.Four) : Mat2 :=
  !![↑(N.1+N.2.2.2), (N.2.1:ℂ)-I*(N.2.2.1:ℂ);
     (N.2.1:ℂ)+I*(N.2.2.1:ℂ),↑(N.1-N.2.2.2)]

theorem hermitianFour_self (N : Benchmark.Four) : (hermitianFour N)ᴴ=hermitianFour N := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [hermitianFour,Matrix.conjTranspose_apply] <;> ring

theorem hermitianFour_det (N : Benchmark.Four) :
    (hermitianFour N).det= (↑(-Benchmark.mink N N):ℂ) := by
  simp only [hermitianFour,det_fin_two_of,Benchmark.mink,Benchmark.eu]
  push_cast
  linear_combination (N.2.2.1:ℂ)^2 * Complex.I_sq

theorem hermitianFour_trace (N : Benchmark.Four) : (hermitianFour N).trace=2*(N.1:ℂ) := by
  simp [hermitianFour,trace_fin_two];ring

theorem normal_trace_pair (N M : Benchmark.Four) :
    ((hermitianFour N).adjugate * hermitianFour M).trace= (↑(-2*Benchmark.mink N M):ℂ) := by
  simp only [hermitianFour,adjugate_fin_two_of,trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Benchmark.mink,Benchmark.eu]
  push_cast
  linear_combination 2*(N.2.2.1:ℂ)*(M.2.2.1:ℂ)*Complex.I_sq

theorem add_one_det (M : Mat2) : (M+1).det=M.det+M.trace+1 := by
  simp [det_fin_two,trace_fin_two];ring

theorem root_identity (M : Mat2) (hd : M.det=1) :
    (M+1)*(M+1)=(M.trace+2) • M := by
  rw [det_fin_two] at hd
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two] <;>
    first | (solve | linear_combination -hd) | ring

def rootScalar (t : ℝ) : ℂ := (↑((Real.sqrt (2*(t+1)))⁻¹):ℂ)

theorem rootScalar_square {t : ℝ} (ht : 0<t+1) : rootScalar t^2=(2*((t:ℂ)+1))⁻¹ := by
  have hp : 0≤2*(t+1) := by positivity
  unfold rootScalar
  rw [←ofReal_pow,inv_pow,Real.sq_sqrt hp]
  push_cast
  rfl

def futureFrame (N : Benchmark.Four) (hn : Benchmark.mink N N= -1) (ht : 0<N.1+1) : Frame :=
  ⟨rootScalar N.1 • (hermitianFour N+1),by
    rw [Matrix.det_smul,Fintype.card_fin,rootScalar_square ht,add_one_det,hermitianFour_det,hn,hermitianFour_trace]
    have h : (2:ℂ)*((N.1:ℂ)+1)≠0 := by exact_mod_cast (show (2:ℝ)*(N.1+1)≠0 by positivity)
    rw [show (↑(-(-1:ℝ)):ℂ)=1 by norm_num,
      show (1:ℂ)+2*↑N.1+1=2*(↑N.1+1) by ring,inv_mul_cancel₀ h]⟩

theorem futureFrame_gram (N : Benchmark.Four) (hn : Benchmark.mink N N= -1) (ht : 0<N.1+1) :
    boostGram (futureFrame N hn ht)=hermitianFour N := by
  have hd : (hermitianFour N).det=1 := by rw [hermitianFour_det,hn];norm_num
  have hstar : star (rootScalar N.1)=rootScalar N.1 := by simp [rootScalar]
  simp only [boostGram,futureFrame,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hermitianFour_self,
    Matrix.conjTranspose_one,hstar]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,←sq,rootScalar_square ht,root_identity _ hd,smul_smul,hermitianFour_trace]
  have h2 : (2:ℂ)*((N.1:ℂ)+1)≠0 := by exact_mod_cast (show (2:ℝ)*(N.1+1)≠0 by positivity)
  rw [show (2*(↑N.1+1):ℂ)⁻¹ * (2*↑N.1+2)=1 by rw [show (2*↑N.1+2:ℂ)=2*(↑N.1+1) by ring,inv_mul_cancel₀ h2],one_smul]

theorem relative_gram (X Y : Frame) :
    boostGram (X⁻¹*Y)=(X⁻¹).val * (boostGram Y) * (X⁻¹).valᴴ := by
  simp [boostGram,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_assoc,Matrix.conjTranspose_mul]

theorem relative_trace_from_normals (X Y : Frame) :
    (boostGram (X⁻¹*Y)).trace=((boostGram X).adjugate*boostGram Y).trace := by
  rw [relative_gram,Matrix.trace_mul_comm ((X⁻¹).val*boostGram Y) _,←Matrix.mul_assoc]
  have invM : (X⁻¹).val=X.val.adjugate := rfl
  rw [invM]
  simp [boostGram,Matrix.adjugate_mul_distrib,Matrix.adjugate_conjTranspose,Matrix.mul_assoc]

#print axioms futureFrame_gram
#print axioms relative_trace_from_normals
end
end LQG.SpinFoam
