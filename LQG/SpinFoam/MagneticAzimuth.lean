import LQG.SpinFoam.AlignedCartanRadial
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! In the true affine CP¹ measure, every unequal magnetic pair vanishes
against an arbitrary radial complex multiplier by rotational invariance.
This includes the complex, spin-dependent radial EPRL phase. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section

def mode (F:ℝ→ℂ) (k l:ℕ) (z:ℂ):ℂ:=F (‖z‖^2)*conj z^k*z^l
def primitiveAngle (n:ℕ):Circle:=Circle.exp (2*Real.pi/(n+1))
theorem primitiveAngle_order (n:ℕ):IsPrimitiveRoot ((primitiveAngle n):ℂ) (n+1) :=by
  have he : ((primitiveAngle n):ℂ)=Complex.exp (2*Real.pi*I/(n+1:ℕ)) := by
    rw [primitiveAngle,Circle.coe_exp];congr 1;push_cast;ring
  rw [he];exact Complex.isPrimitiveRoot_exp _ (by omega)

theorem mode_offdiagonal (F:ℝ→ℂ) {k l:ℕ} (h:k≠l) : (∫z:ℂ,mode F k l z)=0 := by
  let w:=primitiveAngle (k+l)
  let A:=∫z:ℂ,mode F k l z
  have rot: (∫z:ℂ,mode F k l ((w:ℂ)*z))=A:=
    (rotation w).measurePreserving.integral_comp (rotation w).toHomeomorph.measurableEmbedding _
  have nr:‖(w:ℂ)‖=1:=Circle.norm_coe w
  have atz(z:ℂ):mode F k l ((w:ℂ)*z)=(conj (w:ℂ)^k*(w:ℂ)^l)*mode F k l z:=by
    simp only [mode,norm_mul,nr,one_mul,map_mul,mul_pow];ring
  simp_rw [atz,integral_const_mul] at rot
  have one : conj (w:ℂ)*(w:ℂ)=1:=by rw [Complex.conj_mul',nr];norm_num
  have diff:conj (w:ℂ)^k*(w:ℂ)^l≠1:=by
    intro bad
    apply h
    apply (primitiveAngle_order (k+l)).pow_inj (by omega) (by omega)
    calc
      (w:ℂ)^k = (w:ℂ)^k*(conj (w:ℂ)^k*(w:ℂ)^l) := by rw [bad,mul_one]
      _ = (conj (w:ℂ)*(w:ℂ))^k*(w:ℂ)^l := by rw [mul_pow];ring
      _ = _ := by rw [one,one_pow,one_mul]
  have Z:(conj (w:ℂ)^k*(w:ℂ)^l-1)*A=0:=by
    rw [sub_mul,one_mul];exact sub_eq_zero.mpr rot
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr diff)

theorem mode_diagonal (F:ℝ→ℂ)(k:ℕ)(z:ℂ):mode F k k z=F (‖z‖^2)*↑((‖z‖^2)^k) := by
  rw [mode,mul_assoc,←mul_pow,conj_mul'];push_cast;rfl

#print axioms mode_offdiagonal
end
end LQG.SpinFoam.Magnetic
