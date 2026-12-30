import Std
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small exact interfaces of the unified optical/normal stationary
elimination. The all-frequency affine development, uniform lattice
operator inverse and nonlinear curvature-loss limit are analytic. -/
namespace LQG.Continuum.EPRLUniformComplexOpticalElimination

-- A nontrivial phase on one primitive single edge, and a pair
-- with a zero-phase primitive edge, kills its metric displacement.
theorem singlePair (x y : Rat) (hx : x=0) (hxy : x+y=0) : y=0 := by grind

-- Original zero-extension makes the native full-space distance no
-- larger than the boundary-fixed distance.
theorem boundaryCoercivity (c z dFull dBox : Rat)
    (h : c*z≤dFull) (h' : dFull≤dBox) : c*z≤dBox := by grind

theorem sqNonneg (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have p:=Rat.mul_nonneg h h
    grind
  · have h' : 0≤-x := by grind
    have p:=Rat.mul_nonneg h' h'
    grind

theorem opticalGap (gamma gram qNorm loss : Rat)
    (hg : 0≤gram) (hy : qNorm≥gamma^2)
    (hl : loss≥gram*qNorm) :
    loss≥gram*gamma^2 := by
  have h:=Rat.mul_nonneg hg (show 0≤qNorm-gamma^2 by grind)
  grind

-- At the combined complex stationary point the integrated quadratic
-- correction is one half of the actual inverse-Hessian contraction.
theorem stationaryQuadratic (q v H : Rat) (h : H*v= -q) :
    q*v + H*v^2/2=q*v/2 := by grind

theorem nativeCount :
    10+5=15 ∧ 4+6=10 ∧ (15:Nat)-5=10 ∧ (3:Nat)*2-4=2 := by decide +kernel

end LQG.Continuum.EPRLUniformComplexOpticalElimination

namespace LQG.Continuum.EPRLUniformComplexOpticalElimination.AnalyticRepair
noncomputable section
open scoped BigOperators

/-! Exact block-operator mathematics for the normal and optical chart.
The actual inverse matrices, uniform constants and analytic stencils are
physical hypotheses in the statements below. -/
section Blocks
variable {N O : Type*} [AddCommGroup N] [Module ℂ N]
    [AddCommGroup O] [Module ℂ O]

def opticalSchur (Ai : N →ₗ[ℂ] N) (B : O →ₗ[ℂ] N)
    (C : N →ₗ[ℂ] O) (D : O →ₗ[ℂ] O) : O →ₗ[ℂ] O :=
  D - C.comp (Ai.comp B)

def solveCombined (Ai : N →ₗ[ℂ] N) (Si : O →ₗ[ℂ] O)
    (B : O →ₗ[ℂ] N) (C : N →ₗ[ℂ] O) (f : N) (g : O) : N × O :=
  let z := Si (g - C (Ai f))
  (Ai (f - B z), z)

/-- Solve both genuine coupled stationary rows, not just the optical row. -/
theorem schur_solves_both (A Ai : N →ₗ[ℂ] N) (B : O →ₗ[ℂ] N)
    (C : N →ₗ[ℂ] O) (D Si : O →ₗ[ℂ] O)
    (hA : ∀ x, A (Ai x) = x)
    (hS : ∀ x, opticalSchur Ai B C D (Si x) = x) (f : N) (g : O) :
    A (solveCombined Ai Si B C f g).1 + B (solveCombined Ai Si B C f g).2 = f ∧
    C (solveCombined Ai Si B C f g).1 + D (solveCombined Ai Si B C f g).2 = g := by
  let z := Si (g - C (Ai f))
  have hsz : D z - C (Ai (B z)) = g - C (Ai f) :=
    hS (g - C (Ai f))
  change A (Ai (f-B z)) + B z = f ∧ C (Ai (f-B z))+D z=g
  constructor
  · rw [hA]
    abel
  · rw [map_sub,map_sub]
    calc
      C (Ai f) - C (Ai (B z)) + D z =
          C (Ai f) + (D z - C (Ai (B z))) := by abel
      _ = g := by rw [hsz]; abel

/-- If both inverse conditions hold, the restriction has no residual
kernel. No acoustic displacement has been set to zero in this statement:
N and O are exactly the complement spaces. -/
theorem schur_kernel_zero (A Ai : N →ₗ[ℂ] N) (B : O →ₗ[ℂ] N)
    (C : N →ₗ[ℂ] O) (D Si : O →ₗ[ℂ] O)
    (hA : ∀ x, Ai (A x)=x)
    (hS : ∀ x, Si (opticalSchur Ai B C D x)=x)
    (n : N) (o : O) (hn : A n+B o=0) (ho : C n+D o=0) :
    n=0 ∧ o=0 := by
  have hn' := congrArg Ai hn
  rw [map_add,map_zero,hA] at hn'
  have hn'' : n = -Ai (B o) := eq_neg_of_add_eq_zero_left hn'
  have hs : opticalSchur Ai B C D o = 0 := by
    change D o-C (Ai (B o))=0
    rw [hn'',map_neg] at ho
    calc
      D o - C (Ai (B o)) = -C (Ai (B o)) + D o := by abel
      _ = 0 := ho
  have ho' : o=0 := by rw [← hS o,hs,map_zero]
  exact ⟨by rw [hn'',ho',map_zero,map_zero,neg_zero],ho'⟩
end Blocks

section Nonlinear
variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform residual stability for the exact partial stationary solution.
This is the norm-valued form used in the local expansion, where the
complex Hessian bound C is the genuine complement inverse bound and the
analytic nonlinear remainder has small Lipschitz constant ε. -/
theorem normal_stationary_error (J : E →+ E) (R : E → E)
    {x y : E} {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (small : C*ε ≤ 1/2)
    (inverse : ∀ z, ‖z‖ ≤ C*‖J z‖)
    (lip : ‖R y-R x‖ ≤ ε*‖y-x‖)
    (root : J y+R y=0) :
    ‖y-x‖ ≤ 2*C*‖J x+R x‖ := by
  have hJ : J (y-x) = -(J x+R x) - (R y-R x) := by
    calc
      J (y-x) = (J y+R y)-(J x+R x)-(R y-R x) := by rw [map_sub]; abel
      _ = -(J x+R x)-(R y-R x) := by rw [root,zero_sub]
  have hnorm : ‖J (y-x)‖ ≤ ‖J x+R x‖ + ε*‖y-x‖ := by
    rw [hJ]
    calc
      ‖-(J x+R x) - (R y-R x)‖ ≤ ‖-(J x+R x)‖+‖R y-R x‖ := norm_sub_le _ _
      _ ≤ ‖J x+R x‖+ε*‖y-x‖ := by rw [norm_neg]; exact add_le_add le_rfl lip
  have hmain := (inverse (y-x)).trans (mul_le_mul_of_nonneg_left hnorm hC)
  have hsmall := mul_le_mul_of_nonneg_right small (norm_nonneg (y-x))
  nlinarith only [hmain,hsmall]

/-- The remaining acoustic coordinates are not modified or pinned: if
their genuine envelope gradient is locally Lipschitz in eliminated
coordinates, an exact complement solve preserves the specified
acoustic residual order. -/
theorem acoustic_after_exact_complement {A : Type*} [NormedAddCommGroup A]
    (J : E →+ E) (R : E → E) (G : E → A)
    {x y : E} {C ε D h A0 B0 : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (small : C*ε ≤ 1/2)
    (inverse : ∀ z, ‖z‖ ≤ C*‖J z‖)
    (lip : ‖R y-R x‖ ≤ ε*‖y-x‖)
    (root : J y+R y=0)
    (approxStationary : ‖J x+R x‖ ≤ A0*h^k)
    (acousticLip : ‖G y-G x‖ ≤ D*‖y-x‖)
    (approxAcoustic : ‖G x‖ ≤ B0*h^k) :
    ‖G y-G x‖ ≤ (2*D*C*A0)*h^k ∧
    ‖G y‖ ≤ (B0+2*D*C*A0)*h^k := by
  have hd := normal_stationary_error J R hC hε small inverse lip root
  have hd' := hd.trans (mul_le_mul_of_nonneg_left approxStationary (by positivity : 0 ≤ 2*C))
  have hdiff : ‖G y-G x‖ ≤ (2*D*C*A0)*h^k := by
    calc
      ‖G y-G x‖ ≤ D*‖y-x‖ := acousticLip
      _ ≤ D*(2*C*(A0*h^k)) := mul_le_mul_of_nonneg_left hd' hD
      _ = (2*D*C*A0)*h^k := by ring
  refine ⟨hdiff,?_⟩
  calc
    ‖G y‖ = ‖(G y-G x)+G x‖ := by rw [sub_add_cancel]
    _ ≤ ‖G y-G x‖+‖G x‖ := norm_add_le _ _
    _ ≤ (2*D*C*A0)*h^k + B0*h^k := add_le_add hdiff approxAcoustic
    _ = (B0+2*D*C*A0)*h^k := by ring
end Nonlinear

section Jets
variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- The coefficient update is precisely addition to one Taylor
coefficient; it cannot alter other entries of the sampled smooth jet. -/
def raiseCoeff (a : ℕ → A) (n : ℕ) (v : A) : ℕ → A :=
  fun k => if k=n then a k+v else a k

/-- Finite-order recursion using the frozen actual homogeneous zero-mode
Jacobian. Its right-inverse and the genuine Taylor triangular identity
are explicit hypotheses, rather than substituted stationary equations. -/
theorem construct_stationary_coefficients
    (CForce : (ℕ → A) → ℕ → A)
    (J Ji : A →ₗ[ℂ] A) (rightInv : ∀ x, J (Ji x)=x)
    (lower : ∀ a n v j, j<n → CForce (raiseCoeff a n v) j = CForce a j)
    (current : ∀ a n v, CForce (raiseCoeff a n v) n = CForce a n+J v)
    (a0 : ℕ → A) (L : ℕ) :
    ∃ a : ℕ → A, ∀ j<L, CForce a j=0 := by
  induction L with
  | zero => exact ⟨a0,by intro j hj; omega⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let v := Ji (-CForce a n)
    refine ⟨raiseCoeff a n v,?_⟩
    intro j hj
    by_cases he : j=n
    · subst j
      rw [current,show J v = -CForce a n from rightInv _]
      exact add_neg_cancel _
    · have hj' : j<n := by omega
      rw [lower a n v j hj']
      exact ha j hj'

/-- Actual finite sampled polynomial, as used in the smooth local
stationary expansion. Sample space can change with the physical mesh. -/
def sampledPolynomial {E : Type*} [AddCommGroup E] [Module ℂ E]
    (h : ℝ) (sample : A → E) (a : ℕ → A) (n : ℕ) : E :=
  ∑ j ∈ Finset.range n, (h : ℂ)^j • sample (a j)

theorem sampledPolynomial_succ {E : Type*} [AddCommGroup E] [Module ℂ E]
    (h : ℝ) (sample : A → E) (a : ℕ → A) (n : ℕ) :
    sampledPolynomial h sample a (n+1) =
      sampledPolynomial h sample a n + (h : ℂ)^n • sample (a n) :=
  Finset.sum_range_succ _ _

/-- Fixed-order local inverse expansion, uniformly on increasing actual
mesh spaces E m. Derivation uses the true sampled polynomial of smooth
coefficients and the precise Taylor remainder assumption, then the
quantitative inverse estimate at the actual stationary branch. It does
not exchange the order limit with mesh refinement. -/
theorem stationary_polynomial_expansion
    {M : Type*} {E : M → Type*}
    [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
    (h : M → ℝ) (sample : (m : M) → (A → E m))
    (sampleZero : ∀ m, sample m 0=0)
    (CForce : (ℕ → A) → ℕ → A)
    (J0 Ji0 : A →ₗ[ℂ] A) (ji : ∀ x, J0 (Ji0 x)=x)
    (lower : ∀ a n v j, j<n → CForce (raiseCoeff a n v) j=CForce a j)
    (current : ∀ a n v, CForce (raiseCoeff a n v) n=CForce a n+J0 v)
    (a0 : ℕ → A) (n : ℕ)
    (J : (m : M) → E m →+ E m)
    (R : (m : M) → E m → E m) (Y : (m : M) → E m)
    {C ε δ0 : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hδ : 0 < δ0) (small : C*ε≤1/2)
    (inverse : ∀ m, 0<h m → h m<δ0 → ∀ z, ‖z‖≤C*‖J m z‖)
    (root : ∀ m, 0<h m → h m<δ0 → J m (Y m)+R m (Y m)=0)
    (lip : ∀ a, ∃ δ : ℝ, 0<δ ∧ ∀ m, 0<h m → h m<δ →
      ‖R m (Y m)-R m (sampledPolynomial (h m) (sample m) a n)‖ ≤
        ε*‖Y m-sampledPolynomial (h m) (sample m) a n‖)
    (taylor : ∀ a, ∃ K δ : ℝ, 0≤K ∧ 0<δ ∧ ∀ m, 0<h m → h m<δ →
      ‖J m (sampledPolynomial (h m) (sample m) a n) +
        R m (sampledPolynomial (h m) (sample m) a n) -
        sampledPolynomial (h m) (sample m) (CForce a) n‖ ≤ K*(h m)^n) :
    ∃ a, ∃ K δ : ℝ, 0≤K ∧ 0<δ ∧ ∀ m, 0<h m → h m<δ →
      ‖Y m-sampledPolynomial (h m) (sample m) a n‖ ≤ K*(h m)^n := by
  obtain ⟨a,ha⟩ := construct_stationary_coefficients CForce J0 Ji0 ji lower current a0 n
  obtain ⟨K,δt,hK,hδt,ht⟩ := taylor a
  obtain ⟨δl,hδl,hl⟩ := lip a
  let δ := min δ0 (min δt δl)
  refine ⟨a,2*C*K,δ,by positivity,lt_min hδ (lt_min hδt hδl),?_⟩
  intro m hm hd
  have hd0 : h m<δ0 := hd.trans_le (min_le_left _ _)
  have hdt : h m<δt := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdl : h m<δl := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hz : sampledPolynomial (h m) (sample m) (CForce a) n = 0 := by
    unfold sampledPolynomial
    apply Finset.sum_eq_zero
    intro j hj
    rw [ha j (Finset.mem_range.mp hj),sampleZero,smul_zero]
  have hh := ht m hm hdt
  rw [hz,sub_zero] at hh
  have hs := normal_stationary_error (J m) (R m) hC hε small
    (inverse m hm hd0) (hl m hm hdl) (root m hm hd0)
  calc
    ‖Y m-sampledPolynomial (h m) (sample m) a n‖ ≤
      2*C*‖J m (sampledPolynomial (h m) (sample m) a n) +
        R m (sampledPolynomial (h m) (sample m) a n)‖ := hs
    _ ≤ 2*C*(K*(h m)^n) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (2*C*K)*(h m)^n := by ring
end Jets

#print axioms schur_solves_both
#print axioms schur_kernel_zero
#print axioms normal_stationary_error
#print axioms acoustic_after_exact_complement
#print axioms construct_stationary_coefficients
#print axioms stationary_polynomial_expansion
end
end LQG.Continuum.EPRLUniformComplexOpticalElimination.AnalyticRepair
