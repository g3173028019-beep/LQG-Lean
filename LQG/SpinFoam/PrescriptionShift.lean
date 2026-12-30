import LQG.SpinFoam.SimplexKernel
import LQG.SpinFoam.ReggeRapidity

/-! Recent source: J. Martinon, arXiv:2612.32464, §8.2, Eq. (8.5).
Compare two embeddings *before* integrating and with common external phase
conventions. The O(1) insertion survives λ→∞; large-spin ratios ρ/j→γ alone
do not justify equating amplitudes. Does not assert estimates on omitted shells. -/
namespace LQG.SpinFoam
open Complex
open scoped BigOperators ComplexConjugate
noncomputable section

def logRatio (D : VertexDatum) (f : Face) : ℝ :=
  Real.log (sizeSq (transport (D.frame f.val.2) (D.z f)) /
            sizeSq (transport (D.frame f.val.1) (D.z f)))

/-- Isolate the implementation's η, with η=0 and 1 the two physical choices.
We prove the identity for arbitrary real η. -/
def shiftedKernel (γ η : ℝ) (D : VertexDatum) (multiplier : ℕ) : ℂ :=
  ∏ f, coherentKernel (D.twoSpin f * multiplier)
    (γ * (((D.twoSpin f * multiplier : ℕ) : ℝ)/2 + η))
    (transport (D.frame f.val.1) (D.z f)) (transport (D.frame f.val.2) (D.z f))
    (D.front f) (D.back f)

theorem split_phase (n : ℕ) (p δ : ℝ) (a b x y : Spinor) :
    coherentKernel n (p+δ) a b x y =
      exp ((↑(δ*Real.log (sizeSq b/sizeSq a)) : ℂ)*I) * coherentKernel n p a b x y := by
  unfold coherentKernel
  rw [add_mul,ofReal_add,add_mul,exp_add]
  ring

theorem shiftedVertexFactor (γ η : ℝ) (D : VertexDatum) (multiplier : ℕ) :
    shiftedKernel γ η D multiplier =
      exp ((↑((γ*η) * ∑ f,logRatio D f):ℂ)*I) * vertexKernel γ D multiplier := by
  unfold shiftedKernel vertexKernel eprlIntegrand
  simp only [mul_add,split_phase,Finset.prod_mul_distrib]
  congr 1
  rw [← exp_sum]
  congr 1
  rw [Finset.mul_sum,ofReal_sum,Finset.sum_mul]
  rfl

theorem shiftedScaling (γ η : ℝ) (D : VertexDatum) (multiplier : ℕ) :
    normSq (shiftedKernel γ η D multiplier) = rate D ^ multiplier := by
  rw [shiftedVertexFactor,normSq_mul,vertexScaling,normSq_eq_norm_sq,norm_exp_ofReal_mul_I]
  simp

/-- In the SU(2) saddle special case each transported projective spinor has the
same length at the two ends, so this insertion is identically 1 at the saddle. -/
theorem length_preserving_no_shift (γ η : ℝ) (D : VertexDatum) (multiplier : ℕ)
    (h : ∀ f, sizeSq (transport (D.frame f.val.1) (D.z f)) =
              sizeSq (transport (D.frame f.val.2) (D.z f))) :
    shiftedKernel γ η D multiplier = vertexKernel γ D multiplier := by
  have hlog (f : Face) : logRatio D f = 0 := by
    unfold logRatio
    rw [h f,div_self (sizeSq_pos (transport_ne_zero _ (D.nonzero f))).ne',Real.log_one]
  simp [shiftedVertexFactor,hlog]

/-- Opposite saddle log-rapidity sums give conjugate insertions, not generally a
single common phase. This is the ratio of the multiplicative corrections. -/
theorem relative_orientation_phase (γ η : ℝ) (Dpos Dneg : VertexDatum)
    (opposite : ∑ f, logRatio Dneg f = -(∑ f, logRatio Dpos f)) :
    exp ((↑(γ*η * ∑ f,logRatio Dpos f):ℂ)*I) /
      exp ((↑(γ*η * ∑ f,logRatio Dneg f):ℂ)*I) =
        exp ((↑(2 * (γ*η * ∑ f,logRatio Dpos f)):ℂ)*I) := by
  rw [opposite,←exp_sub]
  congr 1
  push_cast
  ring

#print axioms shiftedVertexFactor
#print axioms shiftedScaling
#print axioms relative_orientation_phase
end
end LQG.SpinFoam
