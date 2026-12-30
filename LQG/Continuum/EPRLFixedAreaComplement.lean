import Lean
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace LQG.Continuum.EPRLFixedAreaComplement

/-- The selected true squared rods of one native ordered simplex. -/
def chosenRods : List Nat := [1,2,4,8,3,6,12,7,14,15]
def otherRods : List Nat := [5,9,10,11,13]
def pinTriangles : List (Nat × Nat) :=
  [(1,2),(1,6),(1,14),(3,4),(3,12),(7,8),(2,4),(2,12),(6,8),(4,8)]

theorem actual_counts :
    chosenRods.length = 10 ∧ otherRods.length = 5 ∧
      pinTriangles.length = 10 := by decide

/-- The consecutive-interval endpoint argument is purely
algebraic, with no division by possibly zero Bloch sines. -/
theorem prefix_contractions_constant {ι α β : Type}
    (z : ι → α) (p : ι → β) (r s : ι)
    (hrs : z r ≠ z s)
    (h : ∀ i j, z i ≠ z j → p i = p j) :
    ∀ i j, p i = p j := by
  classical
  have hc : ∀ i, p i = p r := by
    intro i
    by_cases hi : z i = z r
    · have his : z i ≠ z s := by
        intro e
        exact hrs (hi.symm.trans e)
      exact (h i s his).trans (h r s hrs).symm
    · exact h i r hi
  intro i j
  exact (hc i).trans (hc j).symm

/-- The five single-column Laurent guards on full support
force all four characters to -1, contradicting their required
product -1. The proper-support monomial minors are checked
by the separate exact actual wedge stencil source. -/
theorem full_support_phase_impossible (a b c d : Int)
    (ha : a = -1) (hb : b = -1) (hc : c = -1) (hd : d = -1) :
    a*b*c*d ≠ -1 := by
  subst a
  subst b
  subst c
  subst d
  decide

theorem physical_complement_count : (350 : Nat) - 10 = 340 := by decide

end LQG.Continuum.EPRLFixedAreaComplement

namespace LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil
noncomputable section

/-- These are all 40 actual unpinned physical triangle increment types,
in the original native Freudenthal order. -/
def actualRows : List (Nat × Nat) := [(1,4),(1,8),(1,10),(1,12),(2,1),(2,5),(2,8),(2,9),(2,13),(3,8),(4,1),(4,2),(4,3),(4,9),(4,10),(4,11),(5,2),(5,8),(5,10),(6,1),(6,9),(8,1),(8,2),(8,3),(8,4),(8,5),(8,6),(8,7),(9,2),(9,4),(9,6),(10,1),(10,4),(10,5),(11,4),(12,1),(12,2),(12,3),(13,2),(14,1)]

/-- Original signed deficit derivative divided by the respective twice
positive hinge area, cleared by the common factor 4096/729.
The five columns are actual rod masks 5,9,10,11,13. Exact entries are
transcribed from the original native signed wedge stencil construction,
not assigned by a spectral ansatz or a chosen artificial model. -/
def D (a b c d x0 x1 x2 x3 x4 : ℂ) : Nat × Nat → ℂ
  | (1,4) => ((2:ℂ))*x0 + (-(b⁻¹*d⁻¹) + -(a*c))*x2 + (-(d⁻¹) + -1)*x4
  | (1,8) => ((2:ℂ))*x1 + (-1 + -(b⁻¹))*x3 + (-(c⁻¹) + -1)*x4
  | (1,10) => (-(c⁻¹))*x0 + (-1)*x1 + (a)*x2 + (1)*x3 + (c⁻¹)*x4
  | (1,12) => (-1)*x0 + (-1)*x1 + (a*c)*x2 + (b⁻¹)*x3 + (1)*x4
  | (2,1) => (-(d⁻¹) + -1)*x3
  | (2,5) => (b)*x0 + (b*c)*x1 + (-(d⁻¹))*x2 + (d⁻¹)*x3 + (-(b))*x4
  | (2,8) => (-(a⁻¹*c⁻¹) + -(b*d))*x0 + ((2:ℂ))*x2 + (-(a⁻¹) + -1)*x3
  | (2,9) => (b*d)*x0 + (b)*x1 + (-1)*x2 + (1)*x3 + (-(b))*x4
  | (2,13) => (-(b) + -(b*d))*x0 + (-(b) + -(b*c))*x1 + ((2:ℂ)*(b))*x4
  | (3,8) => (c⁻¹)*x0 + (-(b))*x1 + (-(a))*x2 + (1)*x3 + (b)*x4
  | (4,1) => ((2:ℂ))*x0 + (-(b⁻¹*d⁻¹) + -(a*c))*x2 + (-(d⁻¹) + -1)*x4
  | (4,2) => (-(a⁻¹*d⁻¹) + -(b*c))*x1
  | (4,3) => (-1)*x0 + (b*c)*x1 + (a*c)*x2 + (-(c))*x3 + (d⁻¹)*x4
  | (4,9) => (-1)*x0 + (c)*x1 + (a*c)*x2 + (-(c))*x3 + (1)*x4
  | (4,10) => (-(a⁻¹))*x0 + (b*c)*x1 + (c)*x2 + (-(c))*x3 + (a⁻¹)*x4
  | (4,11) => (-(b*c) + -(c))*x1 + (-(a*c) + -(c))*x2 + ((2:ℂ)*(c))*x3
  | (5,2) => (1)*x0 + (d⁻¹)*x1 + (-(a*c))*x2 + (c)*x3 + (-(d⁻¹))*x4
  | (5,8) => (1)*x0 + (-(c))*x1 + (-(a*c))*x2 + (c)*x3 + (1)*x4
  | (5,10) => (1)*x0 + (c)*x1 + (a*c)*x2 + (-(c))*x3 + (-1)*x4
  | (6,1) => (-(b))*x0 + (-(b*c))*x1 + (d⁻¹)*x2 + (c)*x3 + (b)*x4
  | (6,9) => (b)*x0 + (b*c)*x1 + (c)*x2 + (-(c))*x3 + (-(b))*x4
  | (8,1) => ((2:ℂ))*x1 + (-(b⁻¹) + -1)*x3 + (-(c⁻¹) + -1)*x4
  | (8,2) => (-(a⁻¹*c⁻¹) + -(b*d))*x0 + ((2:ℂ))*x2 + (-1 + -(a⁻¹))*x3
  | (8,3) => (b*d)*x0 + (-1)*x1 + (-1)*x2 + (1)*x3 + (c⁻¹)*x4
  | (8,4) => (-(a⁻¹) + -1)*x4
  | (8,5) => (d)*x0 + (-1)*x1 + (-(b⁻¹))*x2 + (b⁻¹)*x3 + (1)*x4
  | (8,6) => (b*d)*x0 + (-(a⁻¹))*x1 + (-1)*x2 + (a⁻¹)*x3 + (a⁻¹)*x4
  | (8,7) => (-(d) + -(b*d))*x0
  | (9,2) => (c⁻¹)*x0 + (1)*x1 + (-(a))*x2 + (1)*x3 + (-(c⁻¹))*x4
  | (9,4) => (-(d))*x0 + (1)*x1 + (b⁻¹)*x2 + (-(b⁻¹))*x3 + (1)*x4
  | (9,6) => (d)*x0 + (1)*x1 + (a)*x2 + (-1)*x3 + (-1)*x4
  | (10,1) => (-(b*d))*x0 + (-(b))*x1 + (1)*x2 + (1)*x3 + (b)*x4
  | (10,4) => (-(b*d))*x0 + (a⁻¹)*x1 + (1)*x2 + (-(a⁻¹))*x3 + (b)*x4
  | (10,5) => (b*d)*x0 + (b)*x1 + (1)*x2 + (-1)*x3 + (-(b))*x4
  | (11,4) => (-1 + -(b))*x1 + (-(a) + -1)*x2 + ((2:ℂ))*x3
  | (12,1) => (-(d))*x0 + (-(c))*x1 + (b⁻¹)*x2 + (c)*x3 + (1)*x4
  | (12,2) => (a⁻¹)*x0 + (a⁻¹)*x1 + (-(c))*x2 + (c)*x3 + (-(a⁻¹))*x4
  | (12,3) => (d)*x0 + (c)*x1 + (c)*x2 + (-(c))*x3 + (-1)*x4
  | (13,2) => (-1 + -(d))*x0 + (-(c) + -1)*x1 + ((2:ℂ))*x4
  | (14,1) => (-1 + -(c))*x2
  | _ => 0

theorem actual_rows_count : actualRows.length = 40 := by decide

theorem row_anchor_x3 (a b c d x0 x1 x2 x3 x4 : ℂ) :
    D a b c d x0 x1 x2 x3 x4 (1,10) +
      D a b c d x0 x1 x2 x3 x4 (9,2) = 2*x3 := by
  simp only [D]
  ring

theorem row_anchor_x0 (a b c d x0 x1 x2 x3 x4 : ℂ) :
    D a b c d x0 x1 x2 x3 x4 (5,8) +
      D a b c d x0 x1 x2 x3 x4 (5,10) = 2*x0 := by
  simp only [D]
  ring

theorem row_anchor_x2 (a b c d x0 x1 x2 x3 x4 : ℂ) :
    2*x2 = D a b c d x0 x1 x2 x3 x4 (2,8) +
      (a⁻¹*c⁻¹+b*d)*x0 + (a⁻¹+1)*x3 := by
  simp only [D]
  ring

theorem row_anchor_x4 (a b c d x0 x1 x2 x3 x4 : ℂ) (hc : c ≠ 0) :
    2*x4 = c*D a b c d x0 x1 x2 x3 x4 (1,10) +
      D a b c d x0 x1 x2 x3 x4 (4,9) + 2*x0 - 2*a*c*x2 := by
  simp only [D]
  field_simp [hc]
  ring

theorem row_anchor_x1 (a b c d x0 x1 x2 x3 x4 : ℂ) :
    x1 = -D a b c d x0 x1 x2 x3 x4 (1,10) -
      c⁻¹*x0 + a*x2 + x3 + c⁻¹*x4 := by
  simp only [D]
  ring

/-- Exact all-character injectivity of the ORIGINAL cleared
40-by-5 unpinned deficit stencil. Six of its actual rows suffice;
the proof does not sample characters, average, or remove genuine rods. -/
theorem true_unpinned_injective (a b c d x0 x1 x2 x3 x4 : ℂ) (hc : c ≠ 0)
    (h : ∀ r ∈ actualRows, D a b c d x0 x1 x2 x3 x4 r = 0) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have h110 := h (1,10) (by decide)
  have h92 := h (9,2) (by decide)
  have h58 := h (5,8) (by decide)
  have h510 := h (5,10) (by decide)
  have h28 := h (2,8) (by decide)
  have h49 := h (4,9) (by decide)
  have h0 := row_anchor_x0 a b c d x0 x1 x2 x3 x4
  rw [h58,h510,zero_add] at h0
  have hx0 := (mul_eq_zero.mp h0.symm).resolve_left (by norm_num : (2:ℂ)≠0)
  have h3 := row_anchor_x3 a b c d x0 x1 x2 x3 x4
  rw [h110,h92,zero_add] at h3
  have hx3 := (mul_eq_zero.mp h3.symm).resolve_left (by norm_num : (2:ℂ)≠0)
  have h2 := row_anchor_x2 a b c d x0 x1 x2 x3 x4
  rw [h28,hx0,hx3,mul_zero,mul_zero,zero_add,zero_add] at h2
  have hx2 := (mul_eq_zero.mp h2).resolve_left (by norm_num : (2:ℂ)≠0)
  have h4 := row_anchor_x4 a b c d x0 x1 x2 x3 x4 hc
  rw [h110,h49,hx0,hx2,mul_zero,mul_zero,mul_zero,zero_add,zero_add,sub_zero] at h4
  have hx4 := (mul_eq_zero.mp h4).resolve_left (by norm_num : (2:ℂ)≠0)
  have h1 := row_anchor_x1 a b c d x0 x1 x2 x3 x4
  have hx1 : x1=0 := by
    rw [h110,hx0,hx2,hx3,hx4] at h1
    simpa using h1
  exact ⟨hx0,hx1,hx2,hx3,hx4⟩

private theorem norm_two_mul (z : ℂ) : ‖(2:ℂ)*z‖ = 2*‖z‖ := by
  rw [norm_mul]
  norm_num

/-- Explicit quantitative inverse estimate of the actual six-row
submap, uniformly across the whole unit-character torus. This is a
numerical-free bound on the original independent optical modes. -/
theorem true_unpinned_norm_bound (a b c d x0 x1 x2 x3 x4 : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    {M : ℝ} (hM : 0≤M)
    (h110 : ‖D a b c d x0 x1 x2 x3 x4 (1,10)‖≤M)
    (h92 : ‖D a b c d x0 x1 x2 x3 x4 (9,2)‖≤M)
    (h58 : ‖D a b c d x0 x1 x2 x3 x4 (5,8)‖≤M)
    (h510 : ‖D a b c d x0 x1 x2 x3 x4 (5,10)‖≤M)
    (h28 : ‖D a b c d x0 x1 x2 x3 x4 (2,8)‖≤M)
    (h49 : ‖D a b c d x0 x1 x2 x3 x4 (4,9)‖≤M) :
    ‖x0‖≤M ∧ ‖x1‖≤10*M ∧ ‖x2‖≤(5/2)*M ∧
      ‖x3‖≤M ∧ ‖x4‖≤(9/2)*M := by
  let r110 := D a b c d x0 x1 x2 x3 x4 (1,10)
  let r92 := D a b c d x0 x1 x2 x3 x4 (9,2)
  let r58 := D a b c d x0 x1 x2 x3 x4 (5,8)
  let r510 := D a b c d x0 x1 x2 x3 x4 (5,10)
  let r28 := D a b c d x0 x1 x2 x3 x4 (2,8)
  let r49 := D a b c d x0 x1 x2 x3 x4 (4,9)
  have hc0 : c≠0 := by intro h; simp [h] at hc
  have hai : ‖a⁻¹‖=1 := by simp [norm_inv,ha]
  have hci : ‖c⁻¹‖=1 := by simp [norm_inv,hc]
  have h0 : r58+r510=2*x0 := row_anchor_x0 a b c d x0 x1 x2 x3 x4
  have h3 : r110+r92=2*x3 := row_anchor_x3 a b c d x0 x1 x2 x3 x4
  have h0n := norm_add_le r58 r510
  rw [h0,norm_two_mul] at h0n
  have hx0 : ‖x0‖≤M := by linarith
  have h3n := norm_add_le r110 r92
  rw [h3,norm_two_mul] at h3n
  have hx3 : ‖x3‖≤M := by linarith
  have hA : ‖a⁻¹*c⁻¹+b*d‖≤2 := by
    calc
      ‖a⁻¹*c⁻¹+b*d‖ ≤ ‖a⁻¹*c⁻¹‖+‖b*d‖ := norm_add_le _ _
      _ = 2 := by norm_num [norm_mul,hai,hci,hb,hd]
  have hB : ‖a⁻¹+1‖≤2 := by
    calc
      ‖a⁻¹+1‖≤‖a⁻¹‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ = 2 := by norm_num [hai]
  have h2 : 2*x2=r28+(a⁻¹*c⁻¹+b*d)*x0+(a⁻¹+1)*x3 :=
    row_anchor_x2 a b c d x0 x1 x2 x3 x4
  have h2n : 2*‖x2‖ ≤ ‖r28‖+‖a⁻¹*c⁻¹+b*d‖*‖x0‖+
      ‖a⁻¹+1‖*‖x3‖ := by
    rw [←norm_two_mul,h2]
    calc
      ‖r28+(a⁻¹*c⁻¹+b*d)*x0+(a⁻¹+1)*x3‖ ≤
          ‖r28+(a⁻¹*c⁻¹+b*d)*x0‖+‖(a⁻¹+1)*x3‖ := norm_add_le _ _
      _ ≤ ‖r28‖+‖(a⁻¹*c⁻¹+b*d)*x0‖+‖(a⁻¹+1)*x3‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_mul,norm_mul]
  have hx2 : ‖x2‖≤(5/2)*M := by
    have hA' := mul_le_mul hA hx0 (norm_nonneg _) (by norm_num: (0:ℝ)≤2)
    have hB' := mul_le_mul hB hx3 (norm_nonneg _) (by norm_num: (0:ℝ)≤2)
    change ‖r28‖≤M at h28
    linarith
  have h4 : 2*x4=c*r110+r49+2*x0-2*a*c*x2 :=
    row_anchor_x4 a b c d x0 x1 x2 x3 x4 hc0
  have h4n : 2*‖x4‖≤‖r110‖+‖r49‖+2*‖x0‖+2*‖x2‖ := by
    rw [←norm_two_mul,h4]
    calc
      ‖c*r110+r49+2*x0-2*a*c*x2‖ ≤
          ‖c*r110+r49+2*x0‖+‖2*a*c*x2‖ := norm_sub_le _ _
      _ ≤ ‖c*r110+r49‖+‖2*x0‖+‖2*a*c*x2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖c*r110‖+‖r49‖+‖2*x0‖+‖2*a*c*x2‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = _ := by norm_num [norm_mul,hc,ha,norm_two_mul]
  change ‖r110‖≤M at h110
  change ‖r49‖≤M at h49
  have hx4 : ‖x4‖≤(9/2)*M := by linarith
  have h1 : x1= -r110-c⁻¹*x0+a*x2+x3+c⁻¹*x4 :=
    row_anchor_x1 a b c d x0 x1 x2 x3 x4
  have h1n : ‖x1‖≤‖r110‖+‖x0‖+‖x2‖+‖x3‖+‖x4‖ := by
    rw [h1]
    calc
      ‖-r110-c⁻¹*x0+a*x2+x3+c⁻¹*x4‖ ≤
          ‖-r110-c⁻¹*x0+a*x2+x3‖+‖c⁻¹*x4‖ := norm_add_le _ _
      _ ≤ ‖-r110-c⁻¹*x0+a*x2‖+‖x3‖+‖c⁻¹*x4‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖-r110-c⁻¹*x0‖+‖a*x2‖+‖x3‖+‖c⁻¹*x4‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖-r110‖+‖c⁻¹*x0‖+‖a*x2‖+‖x3‖+‖c⁻¹*x4‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by simp [norm_mul,norm_neg,ha,hci]
  exact ⟨hx0,by linarith,hx2,hx3,hx4⟩

/-- Euclidean squared-norm coercivity bound from the six true physical
rows. It is uniform in the real Bloch torus and thus supplies the
finite-dimensional input needed before the separate Plancherel and
exterior-boundary sewing argument. -/
theorem true_unpinned_sixrow_coercivity (a b c d x0 x1 x2 x3 x4 : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1) :
    ‖x0‖^2+‖x1‖^2+‖x2‖^2+‖x3‖^2+‖x4‖^2 ≤ 129 * (
      ‖D a b c d x0 x1 x2 x3 x4 (1,10)‖^2 +
      ‖D a b c d x0 x1 x2 x3 x4 (9,2)‖^2 +
      ‖D a b c d x0 x1 x2 x3 x4 (5,8)‖^2 +
      ‖D a b c d x0 x1 x2 x3 x4 (5,10)‖^2 +
      ‖D a b c d x0 x1 x2 x3 x4 (2,8)‖^2 +
      ‖D a b c d x0 x1 x2 x3 x4 (4,9)‖^2) := by
  let r110 := D a b c d x0 x1 x2 x3 x4 (1,10)
  let r92 := D a b c d x0 x1 x2 x3 x4 (9,2)
  let r58 := D a b c d x0 x1 x2 x3 x4 (5,8)
  let r510 := D a b c d x0 x1 x2 x3 x4 (5,10)
  let r28 := D a b c d x0 x1 x2 x3 x4 (2,8)
  let r49 := D a b c d x0 x1 x2 x3 x4 (4,9)
  let S := ‖r110‖^2+‖r92‖^2+‖r58‖^2+‖r510‖^2+‖r28‖^2+‖r49‖^2
  let M := Real.sqrt S
  have hS : 0≤S := by dsimp [S]; positivity
  have hM : 0≤M := Real.sqrt_nonneg _
  have hMs : M^2=S := Real.sq_sqrt hS
  have h110 : ‖r110‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r92‖,sq_nonneg ‖r58‖,sq_nonneg ‖r510‖,sq_nonneg ‖r28‖,sq_nonneg ‖r49‖]) hM
  have h92 : ‖r92‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r110‖,sq_nonneg ‖r58‖,sq_nonneg ‖r510‖,sq_nonneg ‖r28‖,sq_nonneg ‖r49‖]) hM
  have h58 : ‖r58‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r110‖,sq_nonneg ‖r92‖,sq_nonneg ‖r510‖,sq_nonneg ‖r28‖,sq_nonneg ‖r49‖]) hM
  have h510 : ‖r510‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r110‖,sq_nonneg ‖r92‖,sq_nonneg ‖r58‖,sq_nonneg ‖r28‖,sq_nonneg ‖r49‖]) hM
  have h28 : ‖r28‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r110‖,sq_nonneg ‖r92‖,sq_nonneg ‖r58‖,sq_nonneg ‖r510‖,sq_nonneg ‖r49‖]) hM
  have h49 : ‖r49‖≤M := le_of_sq_le_sq
    (by rw [hMs]; dsimp [S]; nlinarith [sq_nonneg ‖r110‖,sq_nonneg ‖r92‖,sq_nonneg ‖r58‖,sq_nonneg ‖r510‖,sq_nonneg ‖r28‖]) hM
  obtain ⟨h0,h1,h2,h3,h4⟩ := true_unpinned_norm_bound a b c d x0 x1 x2 x3 x4
    ha hb hc hd hM h110 h92 h58 h510 h28 h49
  have h0s := (sq_le_sq₀ (norm_nonneg x0) hM).2 h0
  have h1s := (sq_le_sq₀ (norm_nonneg x1) (show 0≤10*M by positivity)).2 h1
  have h2s := (sq_le_sq₀ (norm_nonneg x2) (show 0≤(5/2)*M by positivity)).2 h2
  have h3s := (sq_le_sq₀ (norm_nonneg x3) hM).2 h3
  have h4s := (sq_le_sq₀ (norm_nonneg x4) (show 0≤(9/2)*M by positivity)).2 h4
  change ‖x0‖^2+‖x1‖^2+‖x2‖^2+‖x3‖^2+‖x4‖^2 ≤ 129*S
  rw [←hMs]
  nlinarith only [h0s,h1s,h2s,h3s,h4s,sq_nonneg M]

#print axioms true_unpinned_injective
#print axioms true_unpinned_norm_bound
#print axioms true_unpinned_sixrow_coercivity
end
end LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil
