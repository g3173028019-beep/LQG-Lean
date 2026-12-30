import LQG.Geometry.FourDimensionalMetricJet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-! The actual Christoffel derivative and inverse identity underlying the
four-dimensional 2-jet. All derivatives here are derivatives of metric
fields along coordinate lines. The regularity assumptions explicitly ask
for the differentiable metric and inverse components, not curvature
convergence. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open Filter
open scoped Topology
noncomputable section

def sumR (f : I → ℝ) : ℝ := f 0+f 1+f 2+f 3
def mp (A B : Mat) : Mat := fun i j => sumR (fun k => A i k * B k j)
def ident : Mat := fun i j => if i=j then 1 else 0

theorem mp_assoc (A B C : Mat) : mp (mp A B) C = mp A (mp B C) := by
  funext i j
  simp only [mp, sumR]
  ring

theorem mp_ident (A : Mat) : mp A ident = A := by
  funext i j
  fin_cases j <;> simp [mp, sumR, ident]

theorem ident_mp (A : Mat) : mp ident A = A := by
  funext i j
  fin_cases i <;> simp [mp, sumR, ident]

def inverseField (m mi : Point → Mat) : Prop :=
  ∀ x, mp (mi x) (m x) = ident ∧ mp (m x) (mi x) = ident

theorem inverse_difference (A B C D : Mat)
    (hBA : mp B A = ident) (hCD : mp C D = ident) (i j : I) :
    B i j-D i j = mp (mp B (fun k l => C k l-A k l)) D i j := by
  calc
    B i j-D i j = mp B (mp C D) i j - mp (mp B A) D i j := by
      rw [hCD, hBA, mp_ident, ident_mp]
    _ = _ := by
      simp only [mp, sumR]
      ring

theorem abs_sumR (f : I → ℝ) :
    |sumR f| ≤ sumR (fun i => |f i|) := by
  unfold sumR
  linarith [
    abs_add_le (f 0) (f 1),
    abs_add_le (f 0+f 1) (f 2),
    abs_add_le (f 0+f 1+f 2) (f 3)]

theorem sumR_upper (f : I → ℝ) (C : ℝ) (hf : ∀ i, f i ≤ C) :
    sumR f ≤ 4*C := by
  unfold sumR
  linarith [hf 0,hf 1,hf 2,hf 3]

theorem mp_bound (A D : Mat) (b c : ℝ)
    (hb : 0 ≤ b) (hA : ∀ i j, |A i j| ≤ b) (hD : ∀ i j, |D i j| ≤ c)
    (i j : I) :
    |mp A D i j| ≤ 4*b*c := by
  calc
    |mp A D i j| ≤ sumR (fun k => |A i k*D k j|) := abs_sumR _
    _ ≤ 4*(b*c) := by
      apply sumR_upper
      intro k
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hD k j) (abs_nonneg _) hb
    _ = _ := by ring

/-- Inverse continuity follows from the true inverse identity; no
convergence of inverse components is postulated. -/
theorem inverse_error (A B C D : Mat) (b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hBA : mp B A = ident) (hCD : mp C D = ident)
    (hB : ∀ i j, |B i j| ≤ b) (hD : ∀ i j, |D i j| ≤ b)
    (hAC : ∀ i j, |C i j-A i j| ≤ e) (i j : I) :
    |B i j-D i j| ≤ 16*b*b*e := by
  rw [inverse_difference A B C D hBA hCD i j]
  let E : Mat := fun k l => C k l-A k l
  have hi : ∀ k l, |mp B E k l| ≤ 4*b*e :=
    fun k l => mp_bound B E b e hb hB hAC k l
  calc
    |mp (mp B E) D i j| ≤ 4*(4*b*e)*b :=
      mp_bound (mp B E) D (4*b*e) b (by positivity) hi hD i j
    _ = _ := by ring

def nonInverseClose (x y : Jet) (e : ℝ) : Prop :=
  ∀ s : Slot, match s with
    | .inverse _ _ => True
    | _ => |x s-y s| ≤ e

/-- Actual metric/first/second derivative errors and a regular uniform
inverse bound suffice to control every inverse slot as well. -/
theorem completed_jet_error (m mi n ni : Point → Mat) (x : Point)
    (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hm : inverseField m mi) (hn : inverseField n ni)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet n ni x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet n ni x) e) :
    ∀ s, |fieldJet m mi x s-fieldJet n ni x s| ≤ max e (16*B*B*e) := by
  intro s
  cases s with
  | metric i j => exact (h (.metric i j)).trans (le_max_left _ _)
  | first a i j => exact (h (.first a i j)).trans (le_max_left _ _)
  | second a b i j => exact (h (.second a b i j)).trans (le_max_left _ _)
  | inverse i j =>
      change |mi x i j-ni x i j| ≤ _
      have hAC : ∀ k l, |n x k l-m x k l| ≤ e := by
        intro k l
        rw [abs_sub_comm]
        exact h (.metric k l)
      exact (inverse_error (m x) (mi x) (n x) (ni x) B e hB he
        (hm x).1 (hn x).2 (fun k l => hx (.inverse k l))
        (fun k l => hy (.inverse k l)) hAC i j).trans (le_max_right _ _)

theorem field_einstein_error (m mi n ni : Point → Mat) (x : Point)
    (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hm : inverseField m mi) (hn : inverseField n ni)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet n ni x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet n ni x) e) (i j : I) :
    |einsteinField m mi x i j-einsteinField n ni x i j| ≤
      lipschitz B (einstein i j)*max e (16*B*B*e) :=
  einstein_stability B _ hB (he.trans (le_max_left _ _)) _ _ hx hy
    (completed_jet_error m mi n ni x B e hB he hm hn hx hy h) i j

theorem line_zero (x : Point) (a : I) : line x a 0 = x := by
  funext i
  simp [line]

/-- Exact derivative of the pointwise inverse field, derived by
differentiating mi*m=I and multiplying by the actual inverse. -/
theorem inverse_field_deriv (m mi : Point → Mat) (x : Point) (a : I)
    (hi : inverseField m mi)
    (hm : ∀ i j, HasDerivAt (fun t => m (line x a t) i j)
      (pd (fun y => m y i j) a x) 0)
    (hmi : ∀ i j, HasDerivAt (fun t => mi (line x a t) i j)
      (pd (fun y => mi y i j) a x) 0) (i j : I) :
    pd (fun y => mi y i j) a x =
     -(mp (mp (mi x) (fun k l => pd (fun y => m y k l) a x)) (mi x)) i j := by
  let A : Mat := fun k l => pd (fun y => m y k l) a x
  let D : Mat := fun k l => pd (fun y => mi y k l) a x
  have hz (r s : I) : mp D (m x) r s + mp (mi x) A r s = 0 := by
    have hd (k : I) := (hmi r k).mul (hm k s)
    have hsum := (((hd 0).add (hd 1)).add (hd 2)).add (hd 3)
    have hderiv : HasDerivAt (fun t => mp (mi (line x a t)) (m (line x a t)) r s)
        (mp D (m x) r s + mp (mi x) A r s) 0 := by
      convert hsum using 1
      · funext t
        rfl
      · simp only [line_zero, mp, sumR, A, D]
        ring
    have hc : (fun t => mp (mi (line x a t)) (m (line x a t)) r s) =
        fun _ => ident r s := by
      funext t
      rw [(hi (line x a t)).1]
    rw [hc] at hderiv
    exact hderiv.unique (hasDerivAt_const (x := (0:ℝ)) (c := ident r s))
  have hmD : mp D (m x) = fun r s => -mp (mi x) A r s := by
    funext r s
    linarith [hz r s]
  change D i j = _
  calc
    D i j = mp D (mp (m x) (mi x)) i j := by rw [(hi x).2, mp_ident]
    _ = mp (mp D (m x)) (mi x) i j := by rw [mp_assoc]
    _ = _ := by
      rw [hmD]
      simp only [mp, sumR, A]
      ring

theorem invDerivative_eval (z : Jet) (a i j : I) :
    eval z (invDerivative a i j) =
      -(mp (mp (fun k l => z (.inverse k l))
        (fun k l => z (.first a k l))) (fun k l => z (.inverse k l))) i j := by
  change -(sumR (fun r => sumR (fun s => z (.inverse i r) *
      z (.first a r s) * z (.inverse s j)))) = _
  simp only [mp, sumR]
  ring

theorem gamma_eval (z : Jet) (r a b : I) :
    eval z (gamma r a b) =
      (1/2)*sumR (fun s => z (.inverse r s) *
        (z (.first a s b)+z (.first b s a)-z (.first s a b))) := by
  rfl

theorem dGamma_eval (z : Jet) (k r a b : I) :
    eval z (dGamma k r a b) =
      (1/2)*sumR (fun s =>
         eval z (invDerivative k r s) *
          (z (.first a s b)+z (.first b s a)-z (.first s a b)) +
         z (.inverse r s) *
          (z (.second k a s b)+z (.second k b s a)-z (.second k s a b))) := by
  rfl

noncomputable def christoffelField (m mi : Point → Mat)
    (x : Point) (r a b : I) : ℝ :=
  (1/2)*sumR (fun s => mi x r s *
    (pd (fun y => m y s b) a x + pd (fun y => m y s a) b x -
      pd (fun y => m y a b) s x))

theorem christoffel_field_eval (m mi : Point → Mat) (x : Point) (r a b : I) :
    christoffelField m mi x r a b = eval (fieldJet m mi x) (gamma r a b) := by
  rw [gamma_eval (fieldJet m mi x) r a b]
  rfl

/-- Typed regularity of the actual metric field along the four coordinate
directions, through its first derivatives. -/
structure FieldRegular (m mi : Point → Mat) (x : Point) : Prop where
  metric : ∀ k i j, HasDerivAt (fun t => m (line x k t) i j)
    (pd (fun y => m y i j) k x) 0
  inv : ∀ k i j, HasDerivAt (fun t => mi (line x k t) i j)
    (pd (fun y => mi y i j) k x) 0
  first : ∀ k a i j, HasDerivAt (fun t => pd (fun y => m y i j) a (line x k t))
    (pd (fun y => pd (fun z => m z i j) a y) k x) 0

/-- Actual derivative of the actual coordinate Christoffel field equals the
full second-jet expression including the derivative of the inverse. -/
theorem dChristoffel_field_eval (m mi : Point → Mat) (x : Point)
    (hi : inverseField m mi) (hr : FieldRegular m mi x) (k r a b : I) :
    pd (fun y => christoffelField m mi y r a b) k x =
      eval (fieldJet m mi x) (dGamma k r a b) := by
  let z := fieldJet m mi x
  have hInv (s : I) : pd (fun y => mi y r s) k x = eval z (invDerivative k r s) := by
    rw [inverse_field_deriv m mi x k hi (hr.metric k) (hr.inv k),
      invDerivative_eval]
    rfl
  have hd (s : I) :=
    (hr.inv k r s).mul
      (((hr.first k a s b).add (hr.first k b s a)).sub (hr.first k s a b))
  have hsum := HasDerivAt.const_mul (1/2 : ℝ)
    ((((hd 0).add (hd 1)).add (hd 2)).add (hd 3))
  have hdg : HasDerivAt (fun t => christoffelField m mi (line x k t) r a b)
      (eval z (dGamma k r a b)) 0 := by
    convert hsum using 1
    · funext t
      rfl
    · rw [dGamma_eval]
      simp only [line_zero, Pi.add_apply, Pi.sub_apply, sumR, z, fieldJet, hInv]
  exact hdg.deriv

noncomputable def curvatureField (m mi : Point → Mat) (x : Point) (r s a b : I) : ℝ :=
  pd (fun y => christoffelField m mi y r b s) a x -
  pd (fun y => christoffelField m mi y r a s) b x +
  sumR (fun k => christoffelField m mi x r a k * christoffelField m mi x k b s -
    christoffelField m mi x r b k * christoffelField m mi x k a s)

theorem curvature_field_eval (m mi : Point → Mat) (x : Point)
    (hi : inverseField m mi) (hr : FieldRegular m mi x) (r s a b : I) :
    curvatureField m mi x r s a b = eval (fieldJet m mi x) (riemann r s a b) := by
  unfold curvatureField
  rw [dChristoffel_field_eval m mi x hi hr, dChristoffel_field_eval m mi x hi hr]
  simp_rw [christoffel_field_eval]
  rfl

noncomputable def ricciField (m mi : Point → Mat) (x : Point) (i j : I) : ℝ :=
  sumR (fun k => curvatureField m mi x k i k j)
noncomputable def ricciScalarField (m mi : Point → Mat) (x : Point) : ℝ :=
  sumR (fun i => sumR (fun j => mi x i j * ricciField m mi x i j))
noncomputable def geometricEinstein (m mi : Point → Mat) (x : Point) (i j : I) : ℝ :=
  ricciField m mi x i j-(1/2)*m x i j*ricciScalarField m mi x

/-- The genuine differential curvature, its Ricci contraction and the
four-dimensional Einstein tensor coincide with the stable jet expression. -/
theorem geometric_einstein_eq (m mi : Point → Mat) (x : Point)
    (hi : inverseField m mi) (hr : FieldRegular m mi x) (i j : I) :
    geometricEinstein m mi x i j = einsteinField m mi x i j := by
  unfold geometricEinstein ricciScalarField ricciField
  simp_rw [curvature_field_eval m mi x hi hr]
  rfl

theorem geometric_einstein_stability (m mi n ni : Point → Mat) (x : Point)
    (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hm : inverseField m mi) (hn : inverseField n ni)
    (hmr : FieldRegular m mi x) (hnr : FieldRegular n ni x)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet n ni x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet n ni x) e) (i j : I) :
    |geometricEinstein m mi x i j-geometricEinstein n ni x i j| ≤
      lipschitz B (einstein i j)*max e (16*B*B*e) := by
  rw [geometric_einstein_eq m mi x hm hmr, geometric_einstein_eq n ni x hn hnr]
  exact field_einstein_error m mi n ni x B e hB he hm hn hx hy h i j

#print axioms inverse_error
#print axioms inverse_field_deriv
#print axioms dChristoffel_field_eval
#print axioms geometric_einstein_stability
end
end LQG.Geometry.FourDimensionalMetricJet
