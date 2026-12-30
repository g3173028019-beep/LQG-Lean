import LQG.Phenomenology.CubicalDivergenceWitness

/-! # All real meridian links, including arbitrarily small rotations
For h=[[a,b],[-b,a]], a²+b²=1, the exact z-component response of the
two-sided flux is −2i a b². On D^j_jj(h) this becomes −2i n a^n b²,
n=2j. The relative size and uniformity of the large-j truncation can
therefore be tested without fitting any numerical coefficient.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinAxis LQG.Kinematics.Graph.SpinDiff
open Matrix Finset Real
noncomputable section

def meridian (a b:ℝ) (u:a^2+b^2=1):SU2:=
  ⟨pairMat a b,pair_mem _ _ (by simpa [Complex.normSq_ofReal, pow_two] using u)⟩

theorem meridian_mat (a b:ℝ) (u:a^2+b^2=1):
    (meridian a b u).val=!![(a:ℂ),(b:ℂ);-(b:ℂ),(a:ℂ)]:=by
  change pairMat (a:ℂ) (b:ℂ)=_;simp [pairMat]

theorem z_gen_matrix:generator zAxis=!![Complex.I/2,0;0,-Complex.I/2]:=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [generator,zAxis,pairMat,Complex.div_re,Complex.div_im,Complex.star_def]

theorem meridian_symbol (a b:ℝ) (u:a^2+b^2=1):
    fluxSymbol (meridian a b u) (meridian a b u)-fluxSymbol 1 (meridian a b u)=
      -2*Complex.I*(a:ℂ)*(b:ℂ)^2:=by
  have hu:(a:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast u
  have hi:(1:SU2).val=(1:Two):=rfl
  simp only [fluxSymbol,rotatedGenerator,hi,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,meridian_mat,z_gen_matrix]
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  linear_combination (Complex.I*(a:ℂ))*hu

theorem active_response (nx ny nz:ℕ) (Fx Fy h:SU2) (c:ℂ):
    fullZ c (rawThree nx ny nz Fx Fy) (testTriple h)=
    c*((nz:ℂ)*(h.val 0 0)^(nz-1)*(fluxSymbol h h-fluxSymbol 1 h)):=by
  rw [fullZ,gaussZ_witness,zero_add]
  unfold remainderZ;rw [Fin.sum_univ_three]
  simp only [show testTriple h (0:Fin 3)=1 by rfl,show testTriple h (1:Fin 3)=1 by rfl,show testTriple h (2:Fin 3)=h by rfl,sub_self,zero_add]
  rw [final_leaf,final_leaf,magnetic_flux,magnetic_flux,←mul_sub]

theorem meridian_divergence (nx ny n:ℕ) (hn:0<n) (Fx Fy:SU2) (c:ℂ) (a b:ℝ) (u:a^2+b^2=1):
    fullZ c (rawThree nx ny n Fx Fy) (testTriple (meridian a b u))=
    c*(-2*Complex.I*(n:ℂ)*(a:ℂ)^n*(b:ℂ)^2):=by
  rw [active_response,meridian_symbol,meridian_mat]
  have hp:(a:ℂ)^(n-1)*(a:ℂ)=(a:ℂ)^n:=by rw [←pow_succ];congr 1;omega
  simp only [Matrix.cons_val_zero,Matrix.cons_val',Matrix.of_apply]
  rw [←hp];ring

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.meridian_divergence
