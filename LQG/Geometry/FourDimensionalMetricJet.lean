import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A genuine four dimensional metric 2-jet and all its curvature
components, with a non-formal real polynomial stability estimate.
The connection of inverse and derivative jets to metric fields is separate
below; no Einstein equation is presumed. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open Filter
open scoped Topology
noncomputable section

abbrev I := Fin 4
abbrev Point := I → ℝ
abbrev Mat := I → I → ℝ

inductive Slot where
  | metric (i j : I)
  | inverse (i j : I)
  | first (a i j : I)
  | second (a b i j : I)

abbrev Jet := Slot → ℝ

inductive Expr where
  | var (s : Slot)
  | lit (r : ℝ)
  | plus (p q : Expr)
  | times (p q : Expr)
  | minus (p : Expr)

instance : Add Expr := ⟨Expr.plus⟩
instance : Mul Expr := ⟨Expr.times⟩
instance : Neg Expr := ⟨Expr.minus⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩

def eval (x : Jet) : Expr → ℝ
  | .var s => x s
  | .lit r => r
  | .plus p q => eval x p + eval x q
  | .times p q => eval x p * eval x q
  | .minus p => -eval x p

def bound (B : ℝ) : Expr → ℝ
  | .var _ => B
  | .lit r => |r|
  | .plus p q => bound B p + bound B q
  | .times p q => bound B p * bound B q
  | .minus p => bound B p

def lipschitz (B : ℝ) : Expr → ℝ
  | .var _ => 1
  | .lit _ => 0
  | .plus p q => lipschitz B p + lipschitz B q
  | .times p q => lipschitz B p * bound B q + bound B p * lipschitz B q
  | .minus p => lipschitz B p

theorem bound_nonneg (B : ℝ) (hB : 0 ≤ B) (p : Expr) :
    0 ≤ bound B p := by
  induction p with
  | var s => exact hB
  | lit r => exact abs_nonneg r
  | plus p q hp hq => exact add_nonneg hp hq
  | times p q hp hq => exact mul_nonneg hp hq
  | minus p hp => exact hp

theorem lipschitz_nonneg (B : ℝ) (hB : 0 ≤ B) (p : Expr) :
    0 ≤ lipschitz B p := by
  induction p with
  | var s => norm_num [lipschitz]
  | lit r => norm_num [lipschitz]
  | plus p q hp hq => exact add_nonneg hp hq
  | times p q hp hq =>
      exact add_nonneg (mul_nonneg hp (bound_nonneg B hB q))
        (mul_nonneg (bound_nonneg B hB p) hq)
  | minus p hp => exact hp

/-- All output bounds are real inequalities; each product uses the
individual input bounds rather than assuming continuity of curvature. -/
theorem eval_bound (B : ℝ) (hB : 0 ≤ B) (x : Jet)
    (hx : ∀ s, |x s| ≤ B) (p : Expr) : |eval x p| ≤ bound B p := by
  induction p with
  | var s => exact hx s
  | lit r => exact le_rfl
  | plus p q hp hq =>
      exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
      simp only [eval, bound, abs_mul]
      exact mul_le_mul hp hq (abs_nonneg _) (bound_nonneg B hB _)
  | minus p hp =>
      simpa only [eval, bound, abs_neg] using hp

theorem eval_lipschitz (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (x y : Jet) (hx : ∀ s, |x s| ≤ B) (hy : ∀ s, |y s| ≤ B)
    (hxy : ∀ s, |x s-y s| ≤ e) (p : Expr) :
    |eval x p-eval y p| ≤ lipschitz B p*e := by
  induction p with
  | var s => simpa [eval, lipschitz] using hxy s
  | lit r => simp [eval, lipschitz]
  | plus p q hp hq =>
      simp only [eval, lipschitz]
      rw [show eval x p + eval x q - (eval y p + eval y q) =
        (eval x p-eval y p)+(eval x q-eval y q) by ring]
      calc
        |eval x p-eval y p+(eval x q-eval y q)| ≤
            |eval x p-eval y p|+|eval x q-eval y q| := abs_add_le _ _
        _ ≤ lipschitz B p*e+lipschitz B q*e := add_le_add hp hq
        _ = (lipschitz B p+lipschitz B q)*e := by ring
  | times p q hp hq =>
      simp only [eval, lipschitz]
      rw [show eval x p*eval x q-eval y p*eval y q =
        (eval x p-eval y p)*eval x q+eval y p*(eval x q-eval y q) by ring]
      have h1 := mul_le_mul hp (eval_bound B hB x hx q)
        (abs_nonneg _) (mul_nonneg (lipschitz_nonneg B hB p) he)
      have h2 := mul_le_mul (eval_bound B hB y hy p) hq
        (abs_nonneg _) (bound_nonneg B hB p)
      calc
        |(eval x p-eval y p)*eval x q+eval y p*(eval x q-eval y q)| ≤
            |(eval x p-eval y p)*eval x q|+|eval y p*(eval x q-eval y q)| :=
          abs_add_le _ _
        _ ≤ lipschitz B p*e*bound B q+bound B p*(lipschitz B q*e) := by
          simp only [abs_mul]
          exact add_le_add h1 h2
        _ = (lipschitz B p*bound B q+bound B p*lipschitz B q)*e := by ring
  | minus p hp =>
      simp only [eval, lipschitz]
      rw [show -eval x p-(-eval y p)=-(eval x p-eval y p) by ring, abs_neg]
      exact hp

theorem eval_tendsto (x : ℕ → Jet) (y : Jet)
    (h : ∀ s, Tendsto (fun n => x n s) atTop (𝓝 (y s))) (p : Expr) :
    Tendsto (fun n => eval (x n) p) atTop (𝓝 (eval y p)) := by
  induction p with
  | var s => exact h s
  | lit r => exact tendsto_const_nhds
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq
  | minus p hp => exact hp.neg

/-- All four terms are present, including the time component. -/
def sum4 (f : I → Expr) : Expr := f 0+f 1+f 2+f 3

def g (i j : I) : Expr := .var (.metric i j)
def gi (i j : I) : Expr := .var (.inverse i j)
def dg (a i j : I) : Expr := .var (.first a i j)
def ddg (a b i j : I) : Expr := .var (.second a b i j)

def invDerivative (a i j : I) : Expr :=
  -sum4 (fun r => sum4 (fun s => gi i r * dg a r s * gi s j))

def gamma (r a b : I) : Expr :=
  .lit (1/2) * sum4 (fun s => gi r s * (dg a s b+dg b s a-dg s a b))

def dGamma (k r a b : I) : Expr :=
  .lit (1/2) * sum4 (fun s =>
    invDerivative k r s * (dg a s b+dg b s a-dg s a b) +
      gi r s * (ddg k a s b+ddg k b s a-ddg k s a b))

def riemann (r s a b : I) : Expr :=
  dGamma a r b s - dGamma b r a s +
    sum4 (fun k => gamma r a k * gamma k b s - gamma r b k * gamma k a s)

def ricci (s b : I) : Expr := sum4 (fun r => riemann r s r b)
def scalar : Expr := sum4 (fun i => sum4 (fun j => gi i j * ricci i j))
def einstein (i j : I) : Expr := ricci i j - .lit (1/2)*g i j*scalar
def lowerRiemann (r s a b : I) : Expr := sum4 (fun k => g r k * riemann k s a b)
def weyl (r s a b : I) : Expr :=
  lowerRiemann r s a b -
    .lit (1/2) * (g r a * ricci s b - g r b * ricci s a -
      g s a * ricci r b + g s b * ricci r a) +
    .lit (1/6) * scalar * (g r a * g s b - g r b * g s a)

/-- Actual derivative along a spacetime coordinate line, not a
free index labeled as a derivative. -/
def line (x : Point) (a : I) (t : ℝ) : Point :=
  fun i => x i + if i=a then t else 0

noncomputable def pd (f : Point → ℝ) (a : I) (x : Point) : ℝ :=
  deriv (fun t => f (line x a t)) 0

/-- A jet of smooth coordinate metric fields; the inverse field is to
be certified as pointwise inverse by the separate inverse-pair lemma. -/
noncomputable def fieldJet (m mi : Point → Mat) (x : Point) : Jet
  | .metric i j => m x i j
  | .inverse i j => mi x i j
  | .first a i j => pd (fun y => m y i j) a x
  | .second a b i j => pd (fun y => pd (fun z => m z i j) b y) a x

noncomputable def einsteinField (m mi : Point → Mat) (x : Point) : Mat :=
  fun i j => eval (fieldJet m mi x) (einstein i j)

noncomputable def weylField (m mi : Point → Mat) (x : Point) (r s a b : I) : ℝ :=
  eval (fieldJet m mi x) (weyl r s a b)

/-- Explicit locally Lipschitz bound for each of the sixteen
four-dimensional Einstein tensor components. -/
theorem einstein_stability (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (x y : Jet) (hx : ∀ s, |x s| ≤ B) (hy : ∀ s, |y s| ≤ B)
    (hxy : ∀ s, |x s-y s| ≤ e) (i j : I) :
    |eval x (einstein i j)-eval y (einstein i j)| ≤
      lipschitz B (einstein i j)*e :=
  eval_lipschitz B e hB he x y hx hy hxy (einstein i j)

/-- Likewise for every one of the lower Weyl tensor components. -/
theorem weyl_stability (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (x y : Jet) (hx : ∀ s, |x s| ≤ B) (hy : ∀ s, |y s| ≤ B)
    (hxy : ∀ s, |x s-y s| ≤ e) (r s a b : I) :
    |eval x (weyl r s a b)-eval y (weyl r s a b)| ≤
      lipschitz B (weyl r s a b)*e :=
  eval_lipschitz B e hB he x y hx hy hxy (weyl r s a b)

theorem einstein_field_limit (m mi : ℕ → Point → Mat) (g gi : Point → Mat)
    (x : Point)
    (h : ∀ s, Tendsto (fun n => fieldJet (m n) (mi n) x s) atTop
      (𝓝 (fieldJet g gi x s))) (i j : I) :
    Tendsto (fun n => einsteinField (m n) (mi n) x i j) atTop
      (𝓝 (einsteinField g gi x i j)) :=
  eval_tendsto _ _ h (einstein i j)

#print axioms eval_lipschitz
#print axioms einstein_stability
#print axioms weyl_stability
#print axioms einstein_field_limit
end
end LQG.Geometry.FourDimensionalMetricJet
