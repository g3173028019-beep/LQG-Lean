import LQG.SpinFoam.FiniteFoamWeights
import Mathlib.Analysis.PSeries

/-! A sufficient valence criterion for absolute convergence of a *specified*
finite spin foam with the covered coherent vertices, face weight d_j,
normalized finite angular integration and per-wedge damping d_j^{-p}.
There is no extrapolation to every undeformed foam, nor to refinement. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Finset
noncomputable section

theorem sum_dimensions {F:Type*}[Fintype F](q:F→ℝ)(cut:∀f,q f < -1):
    Summable (fun n:F→ℕ=>∏f:F,dimSpin (n f)^q f) :=by
  classical
  have S(f:F):Summable (fun n:ℕ=>dimSpin n^q f):=by
    have h:(Summable (fun n:ℕ=>(n:ℝ)^q f)):=Real.summable_nat_rpow.mpr (cut f)
    simpa only [Nat.cast_add,Nat.cast_one,dimSpin] using
      (summable_nat_add_iff (f:=fun k:ℕ=>(k:ℝ)^q f) 1).mpr h
  have I(f:F):Integrable (fun n:ℕ=>dimSpin n^q f) Measure.count:=by
    rw [integrable_count_iff]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (dimSpin_pos _).le _)] using S f
  have full:=Integrable.fintype_prod (f:=fun f n=>dimSpin n^q f) (μ:=fun _:F=>(Measure.count:Measure ℕ)) I
  have count_eq:Measure.pi (fun _:F=>(Measure.count:Measure ℕ))=Measure.count:=Measure.ext_of_singleton fun n=>by simp
  rw [count_eq,integrable_count_iff] at full
  have nn(n:F→ℕ):0 ≤ ∏f,dimSpin (n f)^q f:=prod_nonneg (fun f _=>Real.rpow_nonneg (dimSpin_pos _).le _)
  simpa only [Real.norm_of_nonneg (nn _)] using full

variable {V F P:Type*}[Fintype V][Fintype F][DecidableEq F][MeasurableSpace P](μ:Measure P)[IsProbabilityMeasure μ]

theorem absolute_spin_sum (p:ℝ)(inc:V→Face→F)(γ:(F→ℕ)→P→V→ℝ)
    (D:(F→ℕ)→P→V→Boundary)(cross:V→ℕ)(assignment:∀n a v e,(D n a v).twoSpin e=n (inc v e))
    (meas:∀n,AEStronglyMeasurable (fun a=>foamTerm p (γ n a) n (D n a) cross) μ)
    (threshold:∀f:F,2 < (p+1/5)*(degree inc f:ℝ)):
    (∀n,Integrable (fun a=>foamTerm p (γ n a) n (D n a) cross) μ) ∧
    Summable (fun n:F→ℕ=>∫a,‖foamTerm p (γ n a) n (D n a) cross‖ ∂μ):=by
  let q(f:F):ℝ:=1-(p+1/5)*(degree inc f:ℝ)
  let C:=universalConstant^(Fintype.card V)
  let B(n:F→ℕ):=C*∏f:F,dimSpin (n f)^q f
  have bd(n:F→ℕ)(a:P):‖foamTerm p (γ n a) n (D n a) cross‖ ≤ B n:=
    finite_foam_major p (γ n a) inc n (D n a) (assignment n a) cross
  have hi(n:F→ℕ):Integrable (fun a=>foamTerm p (γ n a) n (D n a) cross) μ:=
    (integrable_const (B n)).mono' (meas n) (Filter.Eventually.of_forall (bd n))
  refine ⟨hi,?_⟩
  have sb:Summable B:=(sum_dimensions q (fun f=>by dsimp [q];linarith only [threshold f])).mul_left C
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg fun a=>norm_nonneg _) _ sb
  intro n
  calc
    _ ≤ ∫_a:P,B n ∂μ:=integral_mono (hi n).norm (integrable_const _) (bd n)
    _ = _:=by simp

theorem three_incident_threshold {p:ℝ}(hp:7/15 < p){n:ℕ}(hn:3 ≤ n):2 < (p+1/5)*(n:ℝ):=by
  have h3:(3:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
  have h0:0 ≤ p+1/5:=by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h3 h0,hp]

theorem two_incident_threshold {p:ℝ}(hp:4/5 < p){n:ℕ}(hn:2 ≤ n):2 < (p+1/5)*(n:ℝ):=by
  have h2:(2:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
  have h0:0 ≤ p+1/5:=by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h2 h0,hp]

theorem undamped_high_valence {n:ℕ}(hn:11 ≤ n):2 < ((0:ℝ)+1/5)*(n:ℝ):=by
  have h11:(11:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
  linarith

#print axioms absolute_spin_sum
#print axioms undamped_high_valence
end
end LQG.SpinFoam.Magnetic
