import LQG.Geometry.HighValenceDipoleState

namespace LQG.Geometry.HighValenceDipoleDensity
noncomputable section
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite
open LQG.Geometry.HighValenceDipoleState
open LQG.Geometry.HighValenceHaarRank (allProjector fixed_projection)
open LQG.Geometry.HighValenceRealHaar (P_herm P_idem)
open LQG.Geometry.HighValenceFusionPaths (arbitrary_valence_rank)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def weight (n:ι→ℕ) : ℂ := ((Real.sqrt (rank n:ℝ))⁻¹:ℝ)
def bellMatrix (n:ι→ℕ) : Mat (B n) := weight n •allProjector n

theorem normalized_coeff (n:ι→ℕ) (p q:B n) : normalized n (join n (p,q))=bellMatrix n p q := rfl

/-- Partial trace over the actual incoming magnetic indices of the dipole. -/
def density (n:ι→ℕ) : Mat (B n) := fun p q=>∑r:B n,normalized n (join n (p,r))*star (normalized n (join n (q,r)))

theorem density_product (n:ι→ℕ) : density n=bellMatrix n*(bellMatrix n)ᴴ := by
  ext p q
  simp only [density,normalized_coeff,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem weight_sq (n:ι→ℕ) : weight n*weight n=((rank n:ℝ)⁻¹:ℝ) := by
  unfold weight
  rw [←pow_two,←Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity)]

theorem density_exact (n:ι→ℕ) : density n=((rank n:ℝ)⁻¹:ℝ) •allProjector n := by
  have hw:star (weight n)=weight n := by unfold weight;simp
  rw [density_product,bellMatrix,conjTranspose_smul,P_herm,hw,smul_mul_assoc,mul_smul_comm,smul_smul,P_idem,weight_sq]
  rfl

theorem projector_trace (n:ι→ℕ) : (allProjector n).trace=(rank n:ℂ) := by rw [←Matrix.trace_mulVecLin_eq,(fixed_projection n).trace,arbitrary_valence_rank];rfl

theorem density_nonneg (n:ι→ℕ) : 0 ≤ density n := by rw [density_product];exact (Matrix.posSemidef_self_mul_conjTranspose _).nonneg

theorem density_trace (n:ι→ℕ) (hr:0<rank n) : (density n).trace=1 := by
  rw [density_exact,Matrix.trace_smul,projector_trace]
  have h:(rank n:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
  change Complex.ofReal ((rank n:ℝ)⁻¹)*(rank n:ℂ)=1
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ h

theorem density_square (n:ι→ℕ) : density n*density n=((rank n:ℝ)⁻¹:ℝ) •density n := by
  rw [density_exact,smul_mul_assoc,mul_smul_comm,smul_smul,P_idem,smul_smul]

theorem purity_exact (n:ι→ℕ) (hr:0<rank n) : ((density n*density n).trace).re=(rank n:ℝ)⁻¹ := by
  rw [density_square,Matrix.trace_smul,density_trace n hr]
  simp

#print axioms density_exact
#print axioms density_trace
#print axioms purity_exact
end
end LQG.Geometry.HighValenceDipoleDensity
