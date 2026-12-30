import LQG.Continuum.TwistRealization
import LQG.Continuum.LightlikeAdjoint
/-! Adjoint color polarizations of an explicit orthogonal SU(2) twist.
The three colors are actual traceless anti-Hermitian matrices in the
Lightlike Lie algebra, not mere parity labels. -/
noncomputable section
open Matrix Complex
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube LQG.Continuum.MatrixClass
open Lightlike.SpinFoam
abbrev ColourMat:=Matrix (Fin 2) (Fin 2) ℂ
def code:Fin 3→Plane:=![(1,0),(0,1),(1,1)]
def matrices:Fin 3 → ColourMat:=![
  !![Complex.I,0;0,-Complex.I],!![0,-1;1,0],!![0,-Complex.I;-Complex.I,0]]
theorem i_matrix:qI.val=matrices 0:=by
  change diagonal ![Complex.I,star Complex.I]=_
  ext i j;fin_cases i <;> fin_cases j <;> simp [matrices,Matrix.diagonal_apply]
theorem j_matrix:qJ.val=matrices 1:=by
  change (su2OfColumn 0 1 _).val=_
  simp [su2OfColumn_coe,matrices]
theorem k_matrix:(qI*qJ).val=matrices 2:=by
  change qI.val*qJ.val=_
  rw [i_matrix,j_matrix];ext i j;fin_cases i <;> fin_cases j <;>
    simp [matrices,Matrix.mul_apply,Fin.sum_univ_two]
theorem matrices_code (c:Fin 3):(matrixOf (code c)).val=matrices c:=by
  fin_cases c
  · simpa [matrixOf,code,pick] using i_matrix
  · simpa [matrixOf,code,pick] using j_matrix
  · simpa [matrixOf,code,pick] using k_matrix
theorem actual_colour (c:Fin 3):Lightlike.SU2.IsSu2 (matrices c):=by
  constructor
  · ext i j;fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [matrices,Matrix.conjTranspose_apply]
  · fin_cases c <;> simp [matrices,Matrix.trace,Fin.sum_univ_two]
def colour (c:Fin 3):su2:=⟨matrices c,actual_colour c⟩
def colourSign (a:F):ℝ:=if a=0 then 1 else -1

theorem adjoint_colour (u:Plane) (c:Fin 3):
    adRep (matrixOf u) (colour c)=colourSign (omega u (code c)) • colour c:=by
  let z:=omega u (code c)
  have he:matrixOf u*matrixOf (code c)*(matrixOf u)⁻¹=phase z*matrixOf (code c):=by
    apply mul_inv_eq_iff_eq_mul.mpr
    simpa only [Rel,z,mul_assoc] using word_sign u (code c)
  have hh:=congrArg Subtype.val he
  apply Subtype.ext
  change (matrixOf u).val*matrices c*((matrixOf u)⁻¹).val=colourSign z • matrices c
  rw [←matrices_code c]
  change (matrixOf u*matrixOf (code c)*(matrixOf u)⁻¹).val=_
  rw [he]
  change (phase z).val*(matrixOf (code c)).val=colourSign z • (matrixOf (code c)).val
  rcases binary z with h|h
  · simp [h,colourSign]
  · simp [h,colourSign,Lightlike.SU2.negOne_coe]

theorem shifted_colour (a b:Plane) (c:Fin 3) (h:omega a b=1):
    omega a (code c)=1 ∨ omega b (code c)=1:=by decide +revert
theorem no_neutral_colour {v:Dir→Plane} {i j:Dir} (h:omega (v i) (v j)=1) (c:Fin 3):
    ∃k:Dir,omega (v k) (code c)=1:=by
  rcases shifted_colour (v i) (v j) c h with hi|hj
  · exact ⟨i,hi⟩
  · exact ⟨j,hj⟩
#print axioms actual_colour
#print axioms adjoint_colour
#print axioms no_neutral_colour
end LQG.Continuum.Sheet.Twist
