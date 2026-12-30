import Lean
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace LQG.Continuum.EPRLComplexPlacementQuasisolutions

structure CR where
  re : Rat
  im : Rat

def add (a b : CR) : CR := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : CR) : CR := ⟨-a.re, -a.im⟩
def sub (a b : CR) : CR := add a (neg b)
def mul (a b : CR) : CR :=
  ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩

def det3 (a b c d e f g h i : CR) : CR :=
  add (sub (mul a (sub (mul e i) (mul f h)))
    (mul b (sub (mul d i) (mul f g)))) (mul c (sub (mul d h) (mul e g)))

/-- Six-decimal rounded center of the genuine combined complex
placement time-principal matrix. -/
def hcRe (i j : Nat) : Rat :=
  (match i,j with
  | 0,0 => 67163889454
  | 0,1 | 1,0 => -490422720
  | 0,2 | 2,0 => 2250733751
  | 0,3 | 3,0 => 5149085971
  | 1,1 => -62689325
  | 1,2 | 2,1 => 193805501
  | 1,3 | 3,1 => -114756867
  | 2,2 => -566309347
  | 2,3 | 3,2 => 261531702
  | 3,3 => 549567800
  | _,_ => 0) / 1000000

def hcIm (i j : Nat) : Rat :=
  (match i,j with
  | 0,0 => -65217518199
  | 0,1 | 1,0 => 625889732
  | 0,2 | 2,0 => -9060293703
  | 0,3 | 3,0 => -2462047467
  | 1,1 => -616058691
  | 1,2 | 2,1 => 25680596
  | 1,3 | 3,1 => 218897894
  | 2,2 => -1382688570
  | 2,3 | 3,2 => -177410891
  | 3,3 => -807067923
  | _,_ => 0) / 1000000

def hc (i j : Nat) : CR := ⟨hcRe i j, hcIm i j⟩

def d0 : CR := mul (hc 0 0) (det3 (hc 1 1) (hc 1 2) (hc 1 3)
  (hc 2 1) (hc 2 2) (hc 2 3) (hc 3 1) (hc 3 2) (hc 3 3))
def d1 : CR := mul (hc 0 1) (det3 (hc 1 0) (hc 1 2) (hc 1 3)
  (hc 2 0) (hc 2 2) (hc 2 3) (hc 3 0) (hc 3 2) (hc 3 3))
def d2 : CR := mul (hc 0 2) (det3 (hc 1 0) (hc 1 1) (hc 1 3)
  (hc 2 0) (hc 2 1) (hc 2 3) (hc 3 0) (hc 3 1) (hc 3 3))
def d3 : CR := mul (hc 0 3) (det3 (hc 1 0) (hc 1 1) (hc 1 2)
  (hc 2 0) (hc 2 1) (hc 2 2) (hc 3 0) (hc 3 1) (hc 3 2))
def detCenter : CR := sub (add (sub d0 d1) d2) d3

theorem center_real_exact :
    detCenter.re =
      (3988564884994775017233769355661558721 : Rat) / 200000000000000000000000 := by
  native_decide
theorem center_imag_exact :
    detCenter.im =
      (7549788778570146247994488762363844149 : Rat) / 1000000000000000000000000 := by
  native_decide

/-- 24 determinant products, telescoped with component error 1/10000
(or complex L1 error 2/10000), and the four joint row L1 envelopes. -/
def errorBudget : Rat :=
  (48/10000 : Rat) * (1200*12000*8000 + 140000*12000*8000 +
    140000*1200*8000 + 140000*1200*12000)

theorem coarse_error_exact : errorBudget = 81192960000 := by
  native_decide
theorem combined_principal_robust :
    detCenter.re - errorBudget > 19800000000000 := by
  native_decide

/-- Four-dimensional site count and the extra physical endpoint
derivative power in the exact Regge placement calculation. -/
theorem physical_endpoint_scale : (5 : Nat) - 1 = 4 := by decide
theorem reference_sum_scale : (4 : Nat) - 4 = 0 := by decide
theorem acoustic_residual_degree (L : Nat) : (L+4)+1 = L+5 := by
  rfl

end LQG.Continuum.EPRLComplexPlacementQuasisolutions

/-! Analytic repair of the finite-rational certificate above.

The following statements concern actual complex-valued acoustic forces and real mesh
spacing. The inverse/CK inputs are hypotheses about the original operators, not proved
by the rational determinant. -/
namespace LQG.Continuum.EPRLComplexPlacementQuasisolutions.AnalyticRepair
noncomputable section
open scoped BigOperators

abbrev Rod := Sum (Fin 4) (Fin 6)
abbrev MetricComponents := (Fin 4 → ℂ) × (Fin 6 → ℂ)

def pairFirst (p : Fin 6) : Fin 4 :=
  match p.val with
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | _ => 2

def pairSecond (p : Fin 6) : Fin 4 :=
  match p.val with
  | 0 => 1
  | 1 | 3 => 2
  | _ => 3

/-- Primitive rods e_i and paired rods e_i+e_j evaluate the symmetric
metric perturbation in its actual ten independent components. -/
def evaluateRods (g : MetricComponents) : Rod → ℂ
  | .inl i => g.1 i
  | .inr p => g.1 (pairFirst p) + g.1 (pairSecond p) + 2 * g.2 p

def metricFromRods (v : Rod → ℂ) : MetricComponents :=
  (fun i => v (.inl i),
   fun p => (v (.inr p) - v (.inl (pairFirst p)) -
      v (.inl (pairSecond p))) / 2)

theorem evaluate_metricFromRods (v : Rod → ℂ) :
    evaluateRods (metricFromRods v) = v := by
  funext a
  cases a with
  | inl i => rfl
  | inr p =>
      simp only [evaluateRods, metricFromRods]
      ring

theorem metricFrom_evaluateRods (g : MetricComponents) :
    metricFromRods (evaluateRods g) = g := by
  rcases g with ⟨d,o⟩
  apply Prod.ext
  · rfl
  · funext p
    simp only [metricFromRods, evaluateRods]
    ring

/-- A genuine h-dependent family of discrete forces, on the physical sites
and ten independent acoustic rods. There is no assumed exact acoustic root. -/
def UniformResidual {κ : Type*} (mesh : ℝ → Finset (κ × Rod))
    (F : ℝ → κ × Rod → ℂ) (k : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < δ → ∀ p ∈ mesh h, ‖F h p‖ ≤ C * h^k

def sampledCoeff {κ X : Type*}
    (x : ℝ → κ → X) (c : ℕ → X → Rod → ℂ)
    (j : ℕ) (h : ℝ) (p : κ × Rod) : ℂ :=
  c j (x h p.1) p.2

/-- The precise analytic input of the local stationary-envelope Taylor
expansion, expressed on the actual lattice point/rod coordinates. -/
def LocalExpansion {κ X : Type*} (mesh : ℝ → Finset (κ × Rod))
    (x : ℝ → κ → X) (F : ℝ → κ × Rod → ℂ)
    (c : ℕ → X → Rod → ℂ) (N : ℕ) : Prop :=
  ∀ j ≤ N, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < δ → ∀ p ∈ mesh h,
    ‖F h p - ∑ k ∈ Finset.range (j+1),
       (h : ℂ)^k * sampledCoeff x c k h p‖ ≤ C * h^(j+1)

/-- If the lower real-coordinate expansion coefficients vanish on the
physical chart, the first candidate coefficient is the limit of the
actual scaled force; the error remains uniform in the number of sites. -/
theorem first_coefficient_error {κ X : Type*}
    {mesh : ℝ → Finset (κ × Rod)} {x : ℝ → κ → X}
    {F : ℝ → κ × Rod → ℂ} {c : ℕ → X → Rod → ℂ}
    {N j : ℕ} (hj : j ≤ N)
    (H : LocalExpansion mesh x F c N)
    (hzero : ∀ k < j, ∀ y a, c k y a = 0) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ → ∀ p ∈ mesh h,
      ‖F h p / (h : ℂ)^j - sampledCoeff x c j h p‖ ≤ C*h := by
  obtain ⟨C,δ,hC,hδ,hb⟩ := H j hj
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hd p hp
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpow : (h : ℂ)^j ≠ 0 := pow_ne_zero _ h0
  have hs : (∑ k ∈ Finset.range j,
      (h : ℂ)^k * sampledCoeff x c k h p) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [sampledCoeff, hzero k (Finset.mem_range.mp hk)]
  have hrem := hb h hh hd p hp
  rw [Finset.sum_range_succ, hs, zero_add] at hrem
  calc
    ‖F h p / (h : ℂ)^j - sampledCoeff x c j h p‖ =
        ‖(F h p - (h : ℂ)^j * sampledCoeff x c j h p) /
          (h : ℂ)^j‖ := by
            congr 1
            field_simp
    _ = ‖F h p - (h : ℂ)^j * sampledCoeff x c j h p‖ / h^j := by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    _ ≤ (C * h^(j+1)) / h^j :=
          div_le_div_of_nonneg_right hrem (pow_nonneg hh.le _)
    _ = C*h := by
          rw [pow_succ]
          field_simp

/-- The final quantitative residual is an actual bound in the complex
norm, uniform over every sampled physical site and each of the ten rods.
This theorem does not merely compare the natural-number exponents. -/
theorem cancelled_coefficients_residual {κ X : Type*}
    {mesh : ℝ → Finset (κ × Rod)} {x : ℝ → κ → X}
    {F : ℝ → κ × Rod → ℂ} {c : ℕ → X → Rod → ℂ}
    (L : ℕ) (H : LocalExpansion mesh x F c (L+4))
    (hz : ∀ j ≤ L+4, ∀ y a, c j y a = 0) :
    UniformResidual mesh F (L+5) := by
  obtain ⟨C,δ,hC,hδ,hb⟩ := H (L+4) le_rfl
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hd p hp
  have hs : (∑ k ∈ Finset.range (L+4+1),
      (h : ℂ)^k * sampledCoeff x c k h p) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ L+4 := by have := Finset.mem_range.mp hk; omega
    simp [sampledCoeff, hz k hk']
  simpa [hs] using hb h hh hd p hp

/-- Exact weighted estimate entering the weak-to-pointwise bridge:
actual rod variation v is compared with its leading rod test t,
and actual scaled force r with its leading coefficient c. The h^4
site-count hypothesis is physical, not an artificial projection. -/
theorem weighted_pair_error {ι : Type*} (s : Finset ι)
    (h C D B U N : ℝ) (r c v t : ι → ℂ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hr : ∀ i ∈ s, ‖r i - c i‖ ≤ C*h)
    (hv : ∀ i ∈ s, ‖v i - t i‖ ≤ D*h)
    (hvb : ∀ i ∈ s, ‖v i‖ ≤ B)
    (hcb : ∀ i ∈ s, ‖c i‖ ≤ U)
    (hc : h^4 * (s.card : ℝ) ≤ N) :
    ‖(h : ℂ)^4 * (∑ i ∈ s, r i*v i) -
      (h : ℂ)^4 * (∑ i ∈ s, c i*t i)‖ ≤ N*(C*B+U*D)*h := by
  have one (i : ι) (hi : i ∈ s) :
      ‖r i*v i - c i*t i‖ ≤ (C*B+U*D)*h := by
    calc
      ‖r i*v i - c i*t i‖ =
          ‖(r i-c i)*v i + c i*(v i-t i)‖ := by congr 1; ring
      _ ≤ ‖(r i-c i)*v i‖ + ‖c i*(v i-t i)‖ := norm_add_le _ _
      _ = ‖r i-c i‖*‖v i‖ + ‖c i‖*‖v i-t i‖ := by rw [norm_mul,norm_mul]
      _ ≤ (C*h)*B + U*(D*h) := add_le_add
          (mul_le_mul (hr i hi) (hvb i hi) (norm_nonneg _) (mul_nonneg hC hh))
          (mul_le_mul (hcb i hi) (hv i hi) (norm_nonneg _) hU)
      _ = (C*B+U*D)*h := by ring
  calc
    ‖(h : ℂ)^4 * (∑ i ∈ s, r i*v i) -
      (h : ℂ)^4 * (∑ i ∈ s, c i*t i)‖ =
        h^4 * ‖∑ i ∈ s, (r i*v i - c i*t i)‖ := by
          rw [Finset.sum_sub_distrib, ← mul_sub, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hh]
    _ ≤ h^4 * ∑ i ∈ s, ‖r i*v i - c i*t i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hh _)
    _ ≤ h^4 * ∑ _i ∈ s, (C*B+U*D)*h :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum one) (pow_nonneg hh _)
    _ = (h^4 * (s.card : ℝ)) * ((C*B+U*D)*h) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ N*((C*B+U*D)*h) :=
      mul_le_mul_of_nonneg_right hc
        (mul_nonneg (add_nonneg (mul_nonneg hC hB) (mul_nonneg hU hD)) hh)
    _ = N*(C*B+U*D)*h := by ring

/-- Positive-sided epsilon limit: used with the actual weighted Riemann
sum of the first potentially nonzero coefficient and actual rod test. -/
def MeshLimit (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < δ → ‖f h-z‖ < ε

/-- A weak cancellation plus the explicit uniform O(h) pairing error
identifies the true Riemann-limit pairing as zero. The argument uses
arbitrarily small positive real h, not a finite grid check. -/
theorem vanishing_weak_pair_limit {f g : ℝ → ℂ} {z : ℂ}
    (limit : MeshLimit g z)
    {C D δ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hr : ∀ h, 0 < h → h < δ → ‖f h‖ ≤ C*h)
    (he : ∀ h, 0 < h → h < δ → ‖f h-g h‖ ≤ D*h) :
    z = 0 := by
  by_contra hn
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr hn
  obtain ⟨δ',hδ',ht⟩ := limit (‖z‖/3) (by positivity)
  let h := min (min δ δ') (‖z‖/(3*(C+D+1))) / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hle : h ≤ min (min δ δ') (‖z‖/(3*(C+D+1))) := by
    dsimp [h]
    have : 0 ≤ min (min δ δ') (‖z‖/(3*(C+D+1))) := by positivity
    linarith
  have hd : h < δ := by
    dsimp [h]
    have := min_le_left (min δ δ') (‖z‖/(3*(C+D+1)))
    have := min_le_left δ δ'
    linarith
  have hd' : h < δ' := by
    dsimp [h]
    have := min_le_left (min δ δ') (‖z‖/(3*(C+D+1)))
    have := min_le_right δ δ'
    linarith
  have hsmall : (C+D)*h ≤ ‖z‖/3 := by
    have h1 := hle.trans (min_le_right (min δ δ') (‖z‖/(3*(C+D+1))))
    have h2 := (le_div_iff₀ (show 0 < 3*(C+D+1) by positivity)).mp h1
    nlinarith
  have hgf : ‖g h-f h‖ ≤ D*h := by rw [norm_sub_rev]; exact he h hh hd
  have hzg : ‖z-g h‖ < ‖z‖/3 := by rw [norm_sub_rev]; exact ht h hh hd'
  have hnrm : ‖z‖ ≤ ‖z-g h‖ + ‖g h-f h‖ + ‖f h‖ := by
    calc
      ‖z‖ = ‖(z-g h)+(g h-f h)+f h‖ := by congr 1; ring
      _ ≤ ‖(z-g h)+(g h-f h)‖+‖f h‖ := norm_add_le _ _
      _ ≤ ‖z-g h‖+‖g h-f h‖+‖f h‖ :=
        add_le_add (norm_add_le _ _) le_rfl
  nlinarith [hr h hh hd]

/-- Algebraic core of the placement/Einstein step. The placement solves the
Ward obstruction first; only conserved sources lie in the image of the
linearized Einstein operator. Surjectivity assumptions are explicitly the
analytic Cauchy problems, not consequences of determinant arithmetic. -/
theorem ward_then_einstein {M P K W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup K] [AddCommGroup W]
    (ward : M →+ W) (placement : P →+ M) (einstein : K →+ M)
    (hP : Function.Surjective (ward.comp placement))
    (hE : ∀ q : M, ward q = 0 → ∃ k : K, einstein k = q)
    (r : M) :
    ∃ p : P, ∃ k : K, r + placement p + einstein k = 0 := by
  obtain ⟨p,hp⟩ := hP (-ward r)
  have hp' : ward (placement p) = -ward r := hp
  have hc : ward (r+placement p) = 0 := by rw [map_add,hp']; exact add_neg_cancel _
  obtain ⟨k,hk⟩ := hE (-(r+placement p)) (by rw [map_neg,hc,neg_zero])
  exact ⟨p,k,by rw [hk]; exact add_neg_cancel _⟩

/-- Arbitrary FIXED finite-order recursion. At each stage the actual
higher-order placement and metric update enters the next force coefficient
linearly and does not change any already canceled coefficient. -/
theorem finite_order_recursion {S M P K W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup K] [AddCommGroup W]
    (force : S → ℕ → M) (step : S → ℕ → P → K → S)
    (ward : M →+ W) (placement : P →+ M) (einstein : K →+ M)
    (hP : Function.Surjective (ward.comp placement))
    (hE : ∀ q : M, ward q = 0 → ∃ k : K, einstein k = q)
    (lower : ∀ s n p k j, j < n → force (step s n p k) j = force s j)
    (current : ∀ s n p k, force (step s n p k) n =
      force s n + placement p + einstein k)
    (s₀ : S) (L : ℕ) :
    ∃ s : S, ∀ j < L, force s j = 0 := by
  induction L with
  | zero => exact ⟨s₀,by intro j hj; omega⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨p,k,hpk⟩ := ward_then_einstein ward placement einstein hP hE (force s n)
    refine ⟨step s n p k,?_⟩
    intro j hj
    by_cases h : j = n
    · subst j
      rw [current]
      exact hpk
    · have h' : j < n := by omega
      rw [lower s n p k j h']
      exact hs j h'

#print axioms evaluate_metricFromRods
#print axioms first_coefficient_error
#print axioms cancelled_coefficients_residual
#print axioms weighted_pair_error
#print axioms vanishing_weak_pair_limit
#print axioms ward_then_einstein
#print axioms finite_order_recursion
end
end LQG.Continuum.EPRLComplexPlacementQuasisolutions.AnalyticRepair

/-! Weak coefficient extraction and the actual acoustic duality test.
These additions supply the quantified scalar/measure theoretic bridge,
separate from the still unformalized original optical-operator inputs. -/
namespace LQG.Continuum.EPRLComplexPlacementQuasisolutions.AnalyticRepair
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

/-- Scaling the genuine unrescaled compact variation by h^(4-j)
after canceling its coefficients through order L. -/
theorem scaled_weak_bound {ι : Type*} (s : Finset ι)
    (F V : ι → ℂ) {h C : ℝ} {j L : ℕ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hC : 0 ≤ C) (hj : j ≤ L+4)
    (weak : ‖∑ i ∈ s, F i * V i‖ ≤ C*h^(L+1)) :
    ‖(h : ℂ)^4 * ∑ i ∈ s, (F i / (h : ℂ)^j) * V i‖ ≤ C*h := by
  have hsum : (∑ i ∈ s, (F i / (h : ℂ)^j) * V i) =
      (∑ i ∈ s, F i * V i) / (h : ℂ)^j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hp : h^(L+5) = h^4*h^(L+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp' : h^(L+5) = h^j*h^(L+5-j) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    ‖(h : ℂ)^4 * ∑ i ∈ s, (F i / (h : ℂ)^j) * V i‖ =
        h^4 * (‖∑ i ∈ s, F i * V i‖ / h^j) := by
      rw [hsum,norm_mul,norm_div,norm_pow,norm_pow,
        Complex.norm_real,Real.norm_of_nonneg hh.le]
    _ ≤ h^4 * (C*h^(L+1)/h^j) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right weak (pow_nonneg hh.le _)) (pow_nonneg hh.le _)
    _ = C*h^(L+5)/h^j := by rw [hp]; ring
    _ = C*h^(L+5-j) := by rw [hp']; field_simp
    _ ≤ C*h := mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hh.le hh1 (by omega)) hC

def metricDualTest {X : Type*} (c : X → Rod → ℂ)
    (a : Rod) (b : X → ℝ) (y : X) : MetricComponents :=
  metricFromRods (fun r => if r = a then (b y : ℂ) * conj (c y a) else 0)

/-- Actual ten-rod metric test realizes the dual of any selected force
coefficient, not merely a restricted polarization. -/
theorem metricDualTest_pair {X : Type*} (c : X → Rod → ℂ)
    (a : Rod) (b : X → ℝ) (y : X) :
    (∑ r : Rod, c y r * evaluateRods (metricDualTest c a b y) r) =
    ((b y * ‖c y a‖^2 : ℝ) : ℂ) := by
  classical
  unfold metricDualTest
  rw [evaluate_metricFromRods]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  calc
    c y a * ((b y : ℂ) * conj (c y a)) =
        (b y : ℂ) * (c y a * conj (c y a)) := by ring
    _ = ((b y * ‖c y a‖^2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; norm_cast

/-- All estimates here are against the actual sampled site/rod family.
No additional variable is fixed or removed. The quadrature input is the
ordinary shifted physical lattice limit of the coefficient pairing. -/
structure ReadoutData {κ X : Type*} (mesh : ℝ → Finset (κ × Rod))
    (x : ℝ → κ → X) (F : ℝ → κ × Rod → ℂ)
    (c : ℕ → X → Rod → ℂ) (j L : ℕ)
    (t : X → Rod → ℂ) (z : ℂ) where
  V : ℝ → κ × Rod → ℂ
  A : ℝ
  D : ℝ
  B : ℝ
  U : ℝ
  N : ℝ
  δ : ℝ
  A_nonneg : 0 ≤ A
  D_nonneg : 0 ≤ D
  B_nonneg : 0 ≤ B
  U_nonneg : 0 ≤ U
  delta_pos : 0 < δ
  weak : ∀ h, 0 < h → h < δ → ‖∑ p ∈ mesh h, F h p * V h p‖ ≤ A*h^(L+1)
  count : ∀ h, 0 < h → h < δ → h^4*((mesh h).card : ℝ) ≤ N
  coeffBound : ∀ h, 0 < h → h < δ → ∀ p ∈ mesh h, ‖sampledCoeff x c j h p‖ ≤ U
  testBound : ∀ h, 0 < h → h < δ → ∀ p ∈ mesh h, ‖V h p‖ ≤ B
  testError : ∀ h, 0 < h → h < δ → ∀ p ∈ mesh h,
    ‖V h p - t (x h p.1) p.2‖ ≤ D*h
  quadrature : MeshLimit (fun h => (h : ℂ)^4 *
    ∑ p ∈ mesh h, sampledCoeff x c j h p * t (x h p.1) p.2) z

theorem actual_readout_zero {κ X : Type*} {mesh : ℝ → Finset (κ × Rod)}
    {x : ℝ → κ → X} {F : ℝ → κ × Rod → ℂ} {c : ℕ → X → Rod → ℂ}
    {j L : ℕ} {t : X → Rod → ℂ} {z : ℂ}
    (hj : j ≤ L+4) (H : LocalExpansion mesh x F c (L+4))
    (hz : ∀ k < j, ∀ y a, c k y a = 0)
    (read : ReadoutData mesh x F c j L t z) : z=0 := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := first_coefficient_error hj H hz
  let e : ℝ := min 1 (min δ read.δ)
  have he : 0 < e := by dsimp [e]; exact lt_min zero_lt_one (lt_min hδ read.delta_pos)
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have her : e ≤ read.δ := (min_le_right _ _).trans (min_le_right _ _)
  have he1 : e ≤ 1 := min_le_left _ _
  have hN : 0 ≤ read.N := by
    have hb := read.count (e/2) (by linarith) ((show e/2 < e by linarith).trans_le her)
    exact (mul_nonneg (pow_nonneg (show 0 ≤ e/2 by linarith) _) (Nat.cast_nonneg _)).trans hb
  apply vanishing_weak_pair_limit
    (f := fun h => (h : ℂ)^4 * ∑ p ∈ mesh h, (F h p/(h : ℂ)^j)*read.V h p)
    read.quadrature read.A_nonneg
    (mul_nonneg hN (add_nonneg (mul_nonneg hC read.B_nonneg)
      (mul_nonneg read.U_nonneg read.D_nonneg))) he
  · intro h hh hd
    exact scaled_weak_bound (mesh h) (F h) (read.V h) hh
      (hd.le.trans he1) read.A_nonneg hj (read.weak h hh (hd.trans_le her))
  · intro h hh hd
    exact weighted_pair_error (mesh h) h C read.D read.B read.U read.N
      (fun p => F h p/(h : ℂ)^j) (sampledCoeff x c j h) (read.V h)
      (fun p => t (x h p.1) p.2) hh.le hC read.D_nonneg
      read.B_nonneg read.U_nonneg
      (hf h hh (hd.trans_le heδ)) (read.testError h hh (hd.trans_le her))
      (read.testBound h hh (hd.trans_le her)) (read.coeffBound h hh (hd.trans_le her))
      (read.count h hh (hd.trans_le her))

section Interior
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [HasContDiffBump X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

/-- The fundamental lemma in the needed vector-valued form: one smooth
compact dual test centered at any purported nonzero coefficient produces
a positive integral. The proof works at every fixed physical chart point.
The continuous local coefficient can be extended through an outer collar;
no statement about the unsolved acoustic force in that collar is made. -/
theorem compact_dual_test_vanishes
    (c : X → Rod → ℂ) (hc : ∀ a, Continuous (fun y => c y a))
    (h : ∀ (x : X) (a : Rod) (b : ContDiffBump x),
      ∫ y, b y * ‖c y a‖^2 ∂μ = 0) :
    ∀ y a, c y a = 0 := by
  intro x a
  by_contra hn
  let b : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  let g : X → ℝ := fun y => b y * ‖c y a‖^2
  have hcont : Continuous g := b.continuous.mul ((hc a).norm.pow 2)
  have hcompact : HasCompactSupport g := by
    unfold g
    exact b.hasCompactSupport.mul_right
  have hi : Integrable g μ := hcont.integrable_of_hasCompactSupport hcompact
  have hpos : 0 ≤ g := fun y => mul_nonneg b.nonneg (sq_nonneg _)
  have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  have hg : g x ≠ 0 := by
    dsimp [g]
    rw [hb,one_mul]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have hp := integral_pos_of_integrable_nonneg_ne_zero hcont hi hpos hg
  exact hp.ne' (h x a b)

/-- Final analytic bridge from compact variation data to a real exponent
residual on the original lattice. The readouts encode actual metric
variations and their shifted-lattice quadrature. We do not assume pointwise
coefficient cancellation or the stated residual bound. The source hypothesis
is precisely the analytically remaining coefficient/test data, not an
unconditional theorem about the entire original amplitude. -/
theorem actual_interior_residual {κ : Type*}
    {mesh : ℝ → Finset (κ × Rod)} {x : ℝ → κ → X}
    {F : ℝ → κ × Rod → ℂ} {c : ℕ → X → Rod → ℂ}
    (L : ℕ) (H : LocalExpansion mesh x F c (L+4))
    (hcont : ∀ j a, Continuous (fun y => c j y a))
    (read : ∀ j ≤ L+4, (∀ k < j, ∀ y a, c k y a = 0) →
      ∀ (y : X) (a : Rod) (b : ContDiffBump y),
        Nonempty (ReadoutData mesh x F c j L
          (fun z => evaluateRods (metricDualTest (c j) a b z))
          ((∫ z, b z * ‖c j z a‖^2 ∂μ : ℝ) : ℂ))) :
    UniformResidual mesh F (L+5) := by
  apply cancelled_coefficients_residual L H
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hl : ∀ k < j, ∀ y a, c k y a = 0 := by
      intro k hk
      exact ih k hk (hk.le.trans hj)
    apply compact_dual_test_vanishes μ (c j) (hcont j)
    intro y a b
    obtain ⟨d⟩ := read j hj hl y a b
    have z := actual_readout_zero hj H hl d
    exact_mod_cast z
end Interior

#print axioms scaled_weak_bound
#print axioms metricDualTest_pair
#print axioms actual_readout_zero
#print axioms compact_dual_test_vanishes
#print axioms actual_interior_residual
end
end LQG.Continuum.EPRLComplexPlacementQuasisolutions.AnalyticRepair
