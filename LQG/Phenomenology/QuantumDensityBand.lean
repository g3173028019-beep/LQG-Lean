import LQG.Phenomenology.QuantumDensityBloch
import LQG.Phenomenology.QuantumDensityEndpoints

/-! # The continuous spectral band of the selected sLQC density operator
Construct approximate eigenvalues directly from volume-lattice packets.
The residual is uniformly bounded, while the norm of the underlying
packet grows like √(N+1); a bounded inverse is therefore impossible.
This is a statement of spectral membership, not yet a classification
of spectral type or a claim about the distinct ordering based on
V^{-1/2} pφ V^{-1/2}.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter Set
open scoped BigOperators Topology InnerProductSpace
noncomputable section

def residualVector (N:ℕ) (z:ℂ):Hilb:=dimensionlessDensity (wave N z)-(band z) • wave N z

theorem wave_residual {z:ℂ} (hz:‖z‖=1) {N:ℕ} (hN:0<N):‖residualVector N z‖≤3:=by
  let f:=wave N z;let r:=residualVector N z
  have hstep (j:ℕ):mag (r j)≤2*(errEnvelope j+boundaryBudget N j):=by
    have hE:=defect_action f (wave_bound hz N) j
    have hB:=free_wave_bound hz hN j
    rw [mag_norm]
    have hd: r j=(dimensionlessDensity f j-flat f j)+(flat f j-band z*f j):=by
      change dimensionlessDensity f j-band z*f j=_;ring
    rw [hd];exact (sum_norm_sq ..).trans (by change _≤_ at hB;dsimp only [f] at *;linarith)
  have hsum : (∑'j:ℕ,mag (r j))≤8:=by
    apply le_of_tendsto (hilb_summable r).hasSum.tendsto_sum_nat
    apply Eventually.of_forall;intro n
    have hh:=sum_le_sum (s:=range n) (fun j _=>hstep j)
    rw [←mul_sum,sum_add_distrib] at hh
    linarith [envelope_budget n,boundary_budget N n]
  rw [←hilb_norm] at hsum
  change ‖r‖≤3
  nlinarith [norm_nonneg r]

theorem band_spectrum {z:ℂ} (hz:‖z‖=1):band z∈spectrum ℂ dimensionlessDensity:=by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨inv,hleft⟩:=hu.exists_left_inv
  obtain ⟨N,hN⟩:=exists_nat_gt ((3*‖inv‖)^2)
  let f:=wave (N+1) z
  have ha: inv ((algebraMap ℂ (Hilb→L[ℂ]Hilb) (band z)-dimensionlessDensity) f)=f:=
    congrArg (fun F:Hilb→L[ℂ]Hilb=>F f) hleft
  have he:(algebraMap ℂ (Hilb→L[ℂ]Hilb) (band z)-dimensionlessDensity) f= -(residualVector (N+1) z):=by
    rw [Algebra.algebraMap_eq_smul_one];change band z • f-dimensionlessDensity f= -(dimensionlessDensity f-band z • f);abel
  have hh:‖f‖≤3*‖inv‖:=calc
    _=‖inv (-(residualVector (N+1) z))‖:=by rw [←he,ha]
    _≤‖inv‖*‖-(residualVector (N+1) z)‖:=inv.le_opNorm _
    _≤_:=by rw [norm_neg,mul_comm (3:ℝ)];exact mul_le_mul_of_nonneg_left (wave_residual hz (by omega)) (norm_nonneg _)
  have hn0:0≤3*‖inv‖:=by positivity
  have hu':‖f‖^2≤(3*‖inv‖)^2:=pow_le_pow_left₀ (norm_nonneg f) hh 2
  change ‖wave (N+1) z‖^2≤_ at hu'
  rw [wave_norm hz] at hu';push_cast at hu';linarith

theorem phase_of_density {a:ℝ} (ha:a∈Set.Icc 0 1):∃z:ℂ,‖z‖=1 ∧ band z=a:=by
  let x:=1-2*a
  have hx:-(1:ℝ)≤x ∧ x≤1:=by dsimp [x];constructor <;> linarith [ha.1,ha.2]
  let y:=sqrt (1-x^2)
  have h0:0≤1-x^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
  have hy:y^2=1-x^2:=sq_sqrt h0
  let z:ℂ:=⟨x,y⟩
  have hs:Complex.normSq z=1:=by change x*x+y*y=1;nlinarith
  have hZ:‖z‖=1:=by nlinarith [Complex.sq_norm z,norm_nonneg z]
  have hI:z⁻¹=star z:=by rw [Complex.inv_def,hs];simp
  refine ⟨z,hZ,?_⟩
  rw [band,hI]
  apply Complex.ext
  · change (1/2-(z+star z)/4:ℂ).re=a
    simp [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,z,x];ring
  · change (1/2-(z+star z)/4:ℂ).im=0
    simp [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im,z]

theorem full_real_spectrum : spectrum ℝ dimensionlessDensity=Set.Icc 0 1:=by
  ext a;constructor
  · intro ha
    have hp:dimensionlessDensity.IsPositive:=ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp
    have hh:=spectrum.norm_le_norm_of_mem ha
    rw [density_norm_exact,Real.norm_eq_abs] at hh
    exact ⟨spectrum_nonneg_of_nonneg hp.nonneg ha,(le_abs_self a).trans hh⟩
  · intro ha;obtain ⟨z,hz,he⟩:=phase_of_density ha
    have hh:=band_spectrum hz;rw [he] at hh
    exact (spectrum.algebraMap_mem_iff ℂ).mp hh

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.full_real_spectrum
