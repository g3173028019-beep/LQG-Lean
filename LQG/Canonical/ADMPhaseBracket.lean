import LQG.Canonical.ADMHamiltonianJet
import LQG.Canonical.ADMTestParts

/-! Canonical pairing of the two genuinely differentiated Hamiltonian
densities at the Euclidean spatial metric, with arbitrary nonhomogeneous
momentum. No constraints are imposed. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

def bracketDensity (N M:V3→ℝ) (P:Tensor) (x:V3) :=
  N x * deriv (fun s=>H (curve (weight M (velocity P)) s) P x) 0 -
  M x * deriv (fun s=>H (curve (weight N (velocity P)) s) P x) 0

theorem kill_ultralocal {N M:V3→ℝ} {P:Tensor} (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M)
    (hp:regular P) (x:V3) :
    bracketDensity N M P x=M x*linearScalar (weight N (velocity P)) x -
      N x*linearScalar (weight M (velocity P)) x := by
  simp only [bracketDensity,(density_jet P _ (regular_weight hn (regular_velocity hp)) x).deriv,
    (density_jet P _ (regular_weight hm (regular_velocity hp)) x).deriv]
  change N x*(slope (P x) (M x • velocity P x)-_) - M x*(slope (P x) (N x • velocity P x)-_)=_
  rw [slope_smul,slope_smul];ring

theorem adj_integ (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ} {B:Tensor}
    (hn:ContDiff ℝ 2 N) (hb:regular B) (cn:HasCompactSupport N) :
    Integrable (adjScalar N B) μ :=
  integrable_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>
    (test_integ μ (d2_c hn b a) (hb a b).continuous (d2_compact cn b a)).sub
      (test_integ μ (d2_c hn a a) (hb b b).continuous (d2_compact cn a a))))

theorem integral_bracket_adjoint (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M:V3→ℝ} {P:Tensor}
    (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (hp:regular P) (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    (∫ x,bracketDensity N M P x ∂μ)=
      ∫ x,adjScalar M (weight N (velocity P)) x-adjScalar N (weight M (velocity P)) x ∂μ := by
  let n:=regular_weight hn (regular_velocity hp)
  let m:=regular_weight hm (regular_velocity hp)
  simp_rw [kill_ultralocal hn hm hp]
  rw [integral_sub (linear_integ μ hm n cm) (linear_integ μ hn m cn),
     pair_with_lapse μ hm n cm,pair_with_lapse μ hn m cn,
     integral_sub (adj_integ μ hm n cm) (adj_integ μ hn m cn)]

def hessPair (P:Tensor) (N M:V3→ℝ) (x:V3) :=
  ∑a,∑b,2*P x a b*(N x*d2 M b a x-M x*d2 N b a x)

theorem adj_trace_cancel (N M:V3→ℝ) (P:Tensor) (x:V3) :
    adjScalar M (weight N (velocity P)) x-adjScalar N (weight M (velocity P)) x =
    hessPair P N M x := by
  simp [adjScalar,weight,velocity,superVelocity,hessPair,Fin.sum_univ_three,Matrix.trace,Matrix.one_apply]
  ring

theorem density_bracket_Hessian (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M:V3→ℝ} {P:Tensor}
    (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (hp:regular P) (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    (∫ x,bracketDensity N M P x ∂μ)=∫ x,hessPair P N M x ∂μ := by
  rw [integral_bracket_adjoint μ hn hm hp cn cm];simp_rw [adj_trace_cancel]

#print axioms density_bracket_Hessian
end
end LQG.Canonical.ADMVariation
