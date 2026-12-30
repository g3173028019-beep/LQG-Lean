import LQG.Phenomenology.SolvableClockImpulseReadouts
import LQG.Phenomenology.SolvableClockEnergyTransport

/-! # Spectral-volume orthogonality from exact equal-clock Cauchy data
No isometry or clock group assumption. The first complete equal-time
row is read from the true analytic impulse; all others are uniquely
forced by the symmetric tridiagonal energy recursion. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl
open Complex Real
open scoped ComplexConjugate
noncomputable section

def kronecker (i j:ℕ):ℂ:=if i=j then 1 else 0

private theorem table_symmetric (i j:ℕ):energyRow (kronecker i) j=energyRow (fun r=>kronecker r j) i:=by
  cases i with
  | zero=>cases j with
    | zero=>simp [energyRow,kronecker]
    | succ j=>cases j <;> simp [energyRow,kronecker]
  | succ i=>cases j with
    | zero=>cases i <;> simp [energyRow,kronecker]
    | succ j=>
      simp only [energyRow,kronecker]
      split_ifs <;> first | omega | subst_vars;simp_all

private theorem first_equal (j:ℕ):transition 0 j 0=kronecker 0 j:=by
  have h:=cosine_all_volumes j 0
  have hc:=opposite_clock 0 j 0
  rw [neg_zero] at hc
  have him:=congrArg Complex.im hc;rw [Complex.conj_im] at him
  have hy:rapid 0=0:=by norm_num [rapid]
  apply Complex.ext
  · cases j <;> simpa [kronecker,hy,siteWeight] using h
  · suffices (kronecker 0 j).im=0 by linarith
    unfold kronecker;split <;> rfl

theorem equal_clock_table (i j:ℕ):transition i j 0=kronecker i j:=by
  induction i using Nat.twoStepInduction generalizing j with
  | zero=>exact first_equal j
  | one=>
    have h:=true_intertwining 0 j 0
    have g:=table_symmetric 0 j
    simp_rw [first_equal] at h;rw [g] at h
    simp only [energyRow,first_equal] at h
    have hp:(off 0:ℂ)≠0:=by exact_mod_cast (off_pos 0).ne'
    apply mul_left_cancel₀ hp;linear_combination h
  | more i ih0 ih1=>
    have h:=true_intertwining (i+1) j 0
    have g:=table_symmetric (i+1) j
    conv_lhs at h=>arg 1;intro n;rw [ih1]
    rw [g] at h;simp only [energyRow,ih0,ih1] at h
    have hp:(off (i+1):ℂ)≠0:=by exact_mod_cast (off_pos (i+1)).ne'
    apply mul_left_cancel₀ hp;linear_combination h

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.equal_clock_table
