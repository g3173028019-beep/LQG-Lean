import LQG.SpinFoam.BoundaryCoherentBasis
import LQG.SpinFoam.GeometricFace

/-! Native spinor reproducing kernel on a shared coherent leg. The factor
2j+1 is forced by actual magnetic Schur orthogonality. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

private theorem eint {f : SU2→ℂ} (hf : Continuous f) : Integrable f H :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem magnetic_contract (n : ℕ) (a b : I n→ℂ) :
  ((n:ℂ)+1)*(∫ g : SU2, (∑ i,conj (a i)*D n g i 0)*(∑ j,conj (D n g j 0)*b j) ∂H)=
    ∑ i,conj (a i)*b i := by
  let T (i j : I n) (g : SU2) := (conj (a i)*b j) * (D n g i 0 * conj (D n g j 0))
  have hc (i j) : Continuous (T i j) :=
    continuous_const.mul (((Dc n).matrix_elem i 0).mul (Complex.continuous_conj.comp ((Dc n).matrix_elem j 0)))
  have expand (g : SU2) : (∑ i,conj (a i)*D n g i 0)*(∑ j,conj (D n g j 0)*b j) =
      ∑ i,∑ j,T i j g := by
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold T;ring
  simp_rw [expand]
  rw [integral_finsetSum (f:=fun i g => ∑ j,T i j g) univ (fun i _ =>
      eint (continuous_finsetSum _ (fun j _ => hc i j)))]
  have line (i : I n) : (∫ g : SU2,∑ j,T i j g ∂H)=(conj (a i)*b i)*((n:ℂ)+1)⁻¹ := by
    rw [integral_finsetSum (f:=fun j g => T i j g) univ (fun j _ => eint (hc i j))]
    have ev (j : I n) : (∫ g : SU2,T i j g ∂H)=(conj (a i)*b j)*(if i=j then ((n:ℂ)+1)⁻¹ else 0) := by
      rw [show (∫ g : SU2,T i j g ∂H)=(conj (a i)*b j)*moment i 0 j 0 by unfold T moment;rw [integral_const_mul];rfl]
      simp [schur_same]
    simp_rw [ev]
    simp [mul_ite]
  simp_rw [line]
  rw [←Finset.sum_mul]
  have h : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem reproduces (n : ℕ) (x y : SU2) :
    ((n:ℂ)+1)*(∫ g : SU2,herm (ray x) (ray g)^n * herm (ray g) (ray y)^n ∂H)=herm (ray x) (ray y)^n := by
  simp_rw [magnetic_overlap]
  exact magnetic_contract n (fun i => D n x i 0) (fun i => D n y i 0)

theorem reproduces_spinors (n : ℕ) {x y : Spinor} (hx : sizeSq x=1) (hy : sizeSq y=1) :
    ((n:ℂ)+1)*(∫ g : SU2,herm x (ray g)^n * herm (ray g) y^n ∂H)=herm x y^n := by
  simpa only [ray_lift] using reproduces n (lift x hx) (lift y hy)

theorem reproduces_any (n : ℕ) (x : Spinor) {y : Spinor} (hy : sizeSq y=1) :
    ((n:ℂ)+1)*(∫ g : SU2,herm x (ray g)^n * herm (ray g) y^n ∂H)=herm x y^n := by
  by_cases h : x=(0,0)
  · subst x;cases n <;> simp [herm]
  let v := unitRay x
  have H := reproduces_spinors n (unitRay_norm h) hy
  have eq (b : Spinor) : herm (unitRay x) b^n=(((Real.sqrt (sizeSq x))⁻¹ : ℝ):ℂ)^n*herm x b^n := by
    simp [unitRay,herm_scale_left,mul_pow]
  simp_rw [eq,mul_assoc,integral_const_mul] at H
  have h0 : ((((Real.sqrt (sizeSq x))⁻¹ : ℝ):ℂ)^n)≠0 := by
    exact pow_ne_zero n (by exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr (sizeSq_pos h))).ne')
  apply mul_left_cancel₀ h0
  calc _ = _ := by convert H using 1 <;> ring

#print axioms magnetic_contract
#print axioms reproduces_any
end
end LQG.SpinFoam.Edge
