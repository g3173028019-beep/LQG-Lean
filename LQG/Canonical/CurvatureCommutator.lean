import LQG.Canonical.GaussHamiltonian
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Covariant derivative commutator and gauge covariance
The ordinary mixed partials are *proved* to commute using a C² ℝ³ field and
Schwarz's theorem, not identified as formal labels. This connects the separately
defined connection curvature to its actual action on internal vectors and computes
the first infinitesimal gauge variation F'ₐᵦ[−Dα]=α×Fₐᵦ. -/
namespace LQG.Canonical
open Matrix
noncomputable section

def CTwo (u : Field) : Prop := ∀ i, ContDiff ℝ 2 (fun x => u x i)

private abbrev unit (a : Coord) : V3 := Pi.single a 1

theorem scalarD_fderiv (f : ScalarField) (x : V3) (a : Coord) (h : DifferentiableAt ℝ f x) :
    scalarD f x a = fderiv ℝ f x (unit a) :=
  h.lineDeriv_eq_fderiv

private theorem smoothPartial (f : ScalarField) (b : Coord) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fun y => scalarD f y b) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  simp_rw [fun y => scalarD_fderiv f y b (h1 y)]
  exact h2.clm_apply (differentiable_const (unit b))

theorem coordHessian (f : ScalarField) (hf : ContDiff ℝ 2 f) (x : V3) (a b : Coord) :
    scalarD (fun y => scalarD f y b) x a = fderiv ℝ (fderiv ℝ f) x (unit a) (unit b) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [scalarD_fderiv _ _ _ (smoothPartial f b hf x)]
  simp_rw [fun y => scalarD_fderiv f y b (h1 y)]
  rw [fderiv_clm_apply (h2 x) (differentiableAt_const (unit b))]
  simp

theorem mixed_dCoord (u : Field) (hu : CTwo u) (x : V3) (a b : Coord) :
    dCoord (fun y => dCoord u y b) x a = dCoord (fun y => dCoord u y a) x b := by
  funext i
  let f : ScalarField := fun y => u y i
  change scalarD (fun y => scalarD f y b) x a = scalarD (fun y => scalarD f y a) x b
  rw [coordHessian f (hu i), coordHessian f (hu i)]
  exact (hu i).contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem ctwo_regular (u : Field) (hu : CTwo u) (x : V3) (a : Coord) : RegularIn u x a :=
  fun i => ((hu i).differentiable (by norm_num) x).lineDifferentiableAt (v := unit a)

theorem ctwo_partial_regular (u : Field) (hu : CTwo u) (x : V3) (a b : Coord) :
    RegularIn (fun y => dCoord u y b) x a :=
  fun i => (smoothPartial _ b (hu i) x).lineDifferentiableAt (v := unit a)

theorem regular_cross (f g : Field) (x : V3) (a : Coord) (hf : RegularIn f x a) (hg : RegularIn g x a) :
    RegularIn (fun y => f y ⨯₃ g y) x a := by
  intro i
  have d (j k : Coord) := ((hf j).hasDerivAt.fun_mul (hg k).hasDerivAt).fun_sub
    ((hf k).hasDerivAt.fun_mul (hg j).hasDerivAt)
  fin_cases i
  · exact (d 1 2).differentiableAt
  · exact (d 2 0).differentiableAt
  · exact (d 0 1).differentiableAt

theorem dCoord_add (f g : Field) (x : V3) (a : Coord) (hf : RegularIn f x a) (hg : RegularIn g x a) :
    dCoord (fun y => f y + g y) x a = dCoord f x a + dCoord g x a :=
  funext fun i => ((hf i).hasDerivAt.fun_add (hg i).hasDerivAt).deriv

theorem covDerivative_commutator (A : Form1) (u : Field) (x : V3) (a b : Coord)
    (hA : ChartRegular A x) (hu : CTwo u) :
    covDerivative A (fun y => covDerivative A u y b) x a -
      covDerivative A (fun y => covDerivative A u y a) x b = curvature A x a b ⨯₃ u x := by
  have d (a b : Coord) : dCoord (fun y => covDerivative A u y b) x a =
      dCoord (fun y => dCoord u y b) x a +
        ((dCoord (A b) x a ⨯₃ u x) + (A b x ⨯₃ dCoord u x a)) := by
    change dCoord (fun y => dCoord u y b + A b y ⨯₃ u y) x a = _
    rw [dCoord_add _ _ x a (ctwo_partial_regular u hu x a b)
      (regular_cross (A b) u x a (hA a b) (ctwo_regular u hu x a)),
      dCoord_cross (A b) u x a (hA a b) (ctwo_regular u hu x a)]
  change dCoord (fun y => covDerivative A u y b) x a + A a x ⨯₃ covDerivative A u x b -
    (dCoord (fun y => covDerivative A u y a) x b + A b x ⨯₃ covDerivative A u x a) = _
  rw [d a b, d b a, mixed_dCoord u hu x a b]
  simp only [covDerivative, curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    cross_cross (A a x) (A b x) (u x)]
  abel

theorem covDerivative_neg (A : Form1) (f : Field) (x : V3) (a : Coord) :
    covDerivative A (fun y => -f y) x a = -covDerivative A f x a := by
  have hn : dCoord (fun y => -f y) x a = -dCoord f x a := by
    funext i; simp [dCoord]
  simp only [covDerivative, hn, map_neg, neg_add]

theorem covCurl_gauge (A : Form1) (α : Field) (x : V3) (a b : Coord)
    (hA : ChartRegular A x) (hα : CTwo α) :
    covCurl A (gaugeA A α) x a b = α x ⨯₃ curvature A x a b := by
  change covDerivative A (fun y => -covDerivative A α y b) x a -
    covDerivative A (fun y => -covDerivative A α y a) x b = _
  rw [covDerivative_neg, covDerivative_neg, ← cross_anticomm (curvature A x a b) (α x),
    ← covDerivative_commutator A α x a b hA hα]
  abel

#print axioms mixed_dCoord
#print axioms covDerivative_commutator
#print axioms covCurl_gauge
end
end LQG.Canonical
