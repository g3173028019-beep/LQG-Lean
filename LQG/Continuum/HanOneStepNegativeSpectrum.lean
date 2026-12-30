import LQG.Continuum.HanOnePeriodTraceBound
import LQG.Continuum.HanUnitaryBoundaryChannels
import LQG.Continuum.HanPhysicalTimeSpectrum
import LQG.Continuum.HanSignedProbabilityLoss
/-! All signed one-step boundary eigenvalues are retained; their total
negative spectral weight is bounded by the **one-period** sign deficit.
This is stronger than time-link OS for an even clock and is not a
positive-semidefinite assertion about an arbitrary finite cutoff. -/
noncomputable section
open Complex Finset MeasureTheory Matrix Unitary
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar Pocket CenterResidue
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem nuclear_one_period (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 (∑i,|(transfer_hermitian D ha p g F).eigenvalues i|)≤∫X,‖fullModel (base D) A l g X‖ ∂siteMeasure S:=by
  let h:=transfer_hermitian D ha p g F
  let U:=star h.eigenvectorUnitary
  have E:=diagonal_bound D ha p g (rotateFeatures F U)
  rw [rotate_integral D ha p g] at E
  have q:U.val*transferMatrix D F*U.valᴴ=diagonal (RCLike.ofReal ∘ h.eigenvalues):=by
    simpa only [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using h.conjStarAlgAut_star_eigenvectorUnitary
  change (∑j:Fin F.size, ‖(U.val*transferMatrix D F*U.valᴴ) j j‖)≤_ at E
  rw [q] at E
  have entry (j:Fin F.size):‖(diagonal (RCLike.ofReal ∘ h.eigenvalues):Matrix _ _ ℂ) j j‖=|h.eigenvalues j|:=by
    rw [Matrix.diagonal_apply_eq];exact RCLike.norm_ofReal (K:=ℂ) _
  simpa only [entry] using E
theorem eigen_signed_partition (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 (∑i,(transfer_hermitian D ha p g F).eigenvalues i)=∫X,(fullModel (base D) A l g X).re ∂siteMeasure S:=by
  have tr:(∫X,fullModel (base D) A l g X ∂siteMeasure S)=(transferMatrix D F).trace:=by
    simp_rw [←one_period_sum D F];rw [integral_finsetSum _ (fun j _=>physical_rows_L1 D ha p g F j j)];rfl
  have Z:=hermitian_power_trace (transfer_hermitian D ha p g F) 1
  simp only [pow_one] at Z
  have K:=congrArg Complex.re (tr.trans Z);rw [Complex.ofReal_re] at K
  rw [←K];exact (integral_re (full_L1 (base D) ha p g)).symm
theorem negative_weight_bound (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 2*(∑i,max 0 (-(transfer_hermitian D ha p g F).eigenvalues i))≤
 (∫X,‖fullModel (base D) A l g X‖ ∂siteMeasure S)-(∫X,(fullModel (base D) A l g X).re ∂siteMeasure S):=by
  have e(x:ℝ):2*max 0 (-x)=|x|-x :=by
    rcases le_total 0 x with h|h
    · rw [max_eq_left (by linarith),abs_of_nonneg h];ring
    · rw [max_eq_right (by linarith),abs_of_nonpos h];ring
  rw [Finset.mul_sum];simp_rw [e];rw [Finset.sum_sub_distrib,eigen_signed_partition D ha p g F]
  exact sub_le_sub_right (nuclear_one_period D ha p g F) _
theorem negative_spectral_share {t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C r:ℝ,0≤C ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in Filter.atTop,∀hm:1 ≤ m,aligned t m→∀F:Features (seam D (3*m+1) (t^3/4) g false),
 2*(∑i,max 0 (-(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues i))/(absMass (base D) t g m).toReal≤C*r^m:=by
  obtain ⟨C,r,c,r0,r1,H⟩:=aligned_exponential_sign ht nt (base D) g;refine ⟨C,r,c,r0,r1,?_⟩
  filter_upwards [H] with m h;intro hm al F
  have pos:=absMass_real_pos ht (base D) g hm
  have sc:(∫X,‖fullModel (base D) (3*m+1) (t^3/4) g X‖ ∂siteMeasure S)=(absMass (base D) t g m).toReal:=
   integral_norm_eq_lintegral_eNorm (full_L1 (base D) (by omega) (band_switch ht).1 g).aestronglyMeasurable
  have e:=negative_weight_bound D (by omega:3≤3*m+1) (band_switch ht).1 g F
  rw [sc] at e
  apply le_trans (div_le_div_of_nonneg_right e pos.le)
  rw [sub_div,div_self pos.ne'];exact (h al).2
#print axioms nuclear_one_period
#print axioms negative_spectral_share
end LQG.Continuum.HanReflect
