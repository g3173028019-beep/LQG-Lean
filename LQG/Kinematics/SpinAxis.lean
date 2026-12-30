import LQG.Kinematics.GraphHolonomy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact SU(2) subgroups for every unit internal direction, parametrized by
real coordinates rather than by an assumed exponential or a formal tangent. -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinAxis
open Complex Matrix
structure Direction where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1

def pairMat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a,b; -(star b),star a]

theorem pair_mem (a b : ℂ) (h : normSq a + normSq b = 1) :
    pairMat a b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hh : a * star a + b * star b = 1 := by
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pairMat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact hh
            | (change star b * b + star a * a = 1
               calc _ = a * star a + b * star b := by ring
                    _ = _ := hh)
            | ring
  · simpa [pairMat, Matrix.det_fin_two] using hh

def spinA (n : Direction) (t : ℝ) : ℂ := ⟨Real.cos (t/2), Real.sin (t/2)*n.z⟩
def spinB (n : Direction) (t : ℝ) : ℂ := ⟨Real.sin (t/2)*n.x, Real.sin (t/2)*n.y⟩

theorem norm_pair (n : Direction) (t : ℝ) : normSq (spinA n t) + normSq (spinB n t) = 1 := by
  calc
    _ = Real.cos (t/2)^2 + Real.sin (t/2)^2*(n.x^2+n.y^2+n.z^2) := by
      simp [Complex.normSq_apply, spinA, spinB]; ring
    _ = 1 := by rw [n.unit, mul_one, Real.cos_sq_add_sin_sq]

def curve (n : Direction) (t : ℝ) : SU2 := ⟨_,pair_mem _ _ (norm_pair n t)⟩
def generator (n : Direction) : Matrix (Fin 2) (Fin 2) ℂ := pairMat ⟨0,n.z/2⟩ ⟨n.x/2,n.y/2⟩

theorem curve_zero (n : Direction) : curve n 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [curve, pairMat, spinA, spinB] <;> rfl

private theorem mk_deriv {u v : ℝ → ℝ} {du dv : ℝ}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0) :
    HasDerivAt (fun t => Complex.mk (u t) (v t)) (Complex.mk du dv) 0 := by
  simpa only [Complex.mk_eq_add_mul_I, Pi.add_apply] using hu.ofReal_comp.fun_add (hv.ofReal_comp.mul_const I)

theorem curve_tangent (n : Direction) (i j : Fin 2) :
    HasDerivAt (fun t => (curve n t).val i j) (generator n i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t/2)) 0 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).div_const 2).cos
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t/2)) (1/2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).div_const 2).sin
  have hm (a : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t/2)*a) (a/2) 0 := by
    convert hs.mul_const a using 1; ring
  fin_cases i <;> fin_cases j
  · exact mk_deriv hc (hm n.z)
  · exact mk_deriv (hm n.x) (hm n.y)
  · exact (mk_deriv (hm n.x) (hm n.y).neg).neg
  · exact mk_deriv hc (hm n.z).neg

/-- All directions are physical anti-Hermitian traceless generators. -/
theorem generator_skew (n : Direction) : star (generator n) = -(generator n) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [generator,pairMat]

theorem generator_traceless (n : Direction) : (generator n).trace = 0 := by
  apply Complex.ext <;> simp [generator,pairMat,Matrix.trace, Fin.sum_univ_two]

#print axioms curve_tangent
#print axioms generator_skew
#print axioms generator_traceless
end LQG.Kinematics.Graph.SpinAxis
