import LQG.SpinFoam.FixedSpinBoostTail
import LQG.SpinFoam.PhysicalHaarReturn

/-! Even one fixed nonzero spin has a non-square-integrable coherent return
on the whole Lorentz group; its extremal magnetic polarization alone is
enough. The spin-zero channel is treated separately by its exact Harish–
Chandra kernel. The finite fully contracted 4-simplex is not contradicted. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Filter Finset Laplace Edge LightlikePort
open scoped ENNReal Topology
noncomputable section

theorem infrared_tail {f:ℝ→ℝ}{c:ℝ}(hc:0<c)(bound:∀ᶠ R:ℝ in atTop,c ≤ f R):
    (∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (f R))=⊤:=by
  obtain ⟨T,h⟩:=eventually_atTop.mp bound
  let S:=max T 0
  have m:∫⁻R in Ioi S,ENNReal.ofReal c ≤ ∫⁻R in Ioi S,ENNReal.ofReal (f R):=
    setLIntegral_mono' measurableSet_Ioi fun R hr=>ENNReal.ofReal_le_ofReal (h R ((le_max_left _ _).trans (mem_Ioi.mp hr).le))
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioi,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] at m
  exact top_unique (m.trans (lintegral_mono_set (Ioi_subset_Ioi (le_max_right _ _))))

theorem nonzero_spin_radial_diverges (γ:ℝ){n:ℕ}(hn:0<n):
    (∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ n R))=⊤:=by
  let L:ℝ:=(‖outgoingCoeff γ n‖/2)^2
  have pos:0<L:=sq_pos_of_pos (half_pos (norm_pos_iff.mpr (outgoing_nonzero γ hn)))
  apply infrared_tail (c:=L/2) (half_pos pos)
  filter_upwards [(edge_return_limit γ hn).eventually_const_lt (half_lt_self pos)] with R hR
  exact (le_of_lt hR).trans (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun k=>‖magneticTransfer γ (R/2) n k‖^2)
      (fun k _=>sq_nonneg _) (mem_range.mpr (Nat.succ_pos n))) (sq_nonneg _))

theorem zero_spin_power (γ:ℝ)(G:Frame):dressedReturn γ 0 G=sphericalBound (coshDist G)^2:=by
  have P(g:rotations):polarizationPower γ 0 1 G g=sphericalBound (coshDist G)^2:=by
    simp only [polarizationPower,physicalFace,zero_spin_density,integral_complex_ofReal,frame_pair_radial_mass,inv_one,one_mul,Nat.cast_zero,zero_add,mul_one,norm_mul,coherentPhase_norm,Complex.norm_real,
      Real.norm_of_nonneg (mul_pos Real.pi_pos (sphericalBound_pos G)).le]
    field_simp
  simp [dressedReturn,P]

theorem zero_spin_radial_diverges (γ:ℝ):
    (∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ 0 R))=⊤:=by
  apply infrared_tail (c:=1) zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have pos:0<R:=zero_lt_one.trans_le hR
  have dist:coshDist (cartanFrame R)=Real.cosh R:=by rw [←cartan_bridge,coshDist_diagR]
  have C:=intrinsic_response γ 0 (cartanFrame R)
  rw [zero_spin_power,dist,Real.arcosh_cosh pos.le] at C
  change 1 ≤ Real.sinh R^2*magneticMass γ R 0
  rw [←C,sphericalBound,Real.arcosh_cosh pos.le,if_neg pos.ne']
  have s:Real.sinh R≠0:=(Real.sinh_pos_iff.mpr pos).ne'
  rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 s)]
  nlinarith

theorem physical_quadratic_diverges (γ:ℝ)(n:ℕ):
    (∫⁻G:Frame,ENNReal.ofReal (dressedReturn γ n G) ∂haarC)=⊤:=by
  rw [physical_haar_return]
  have mass:(∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ n R))=⊤:=by
    cases n with
    | zero=>exact zero_spin_radial_diverges γ
    | succ j=>exact nonzero_spin_radial_diverges γ (Nat.succ_pos _)
  rw [mass,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
#print axioms nonzero_spin_radial_diverges
#print axioms zero_spin_radial_diverges
#print axioms physical_quadratic_diverges
end
end LQG.SpinFoam.Magnetic
