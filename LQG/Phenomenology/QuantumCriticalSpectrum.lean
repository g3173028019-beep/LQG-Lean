import LQG.Phenomenology.QuantumDensityBand

/-! # Exact physical matter-density spectrum, including units
The alternative massless scalar ordering V⁻¹pφ²V⁻¹/2 in sLQC has
complex spectrum precisely the real interval [0,ρcrit] on the
positive-volume sector. Neither edge is a normalizable eigenstate.
Membership of interior values is spectral; no claim of an eigenvector
or of absolute continuity follows merely from approximate eigenstates.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Set
open scoped Topology Pointwise InnerProductSpace
noncomputable section

def densityOp (M:Model):Hilb→L[ℂ]Hilb:=rhoC M • dimensionlessDensity

theorem physical_density_spectrum (M:Model):
    spectrum ℂ (densityOp M)=Complex.ofReal '' Set.Icc 0 (rhoC M):=by
  letI : Nontrivial (Hilb→L[ℂ]Hilb):=⟨⟨dimensionlessDensity,0,fun h=>by
    have he:=density_norm_exact;rw [h,norm_zero] at he;norm_num at he⟩⟩
  have hc:0<rhoC M:=by unfold rhoC;positivity [pi_pos,M.G_pos,M.γ_pos,M.lam_pos]
  have hh : (spectrum ℝ dimensionlessDensity).Nonempty:=by rw [full_real_spectrum];exact ⟨0,by simp⟩
  have hp:dimensionlessDensity.IsPositive:=ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp
  have hsp:IsSelfAdjoint (densityOp M):=by unfold densityOp;exact (IsSelfAdjoint.all (rhoC M)).smul hp.isSelfAdjoint
  have hR:spectrum ℝ (densityOp M)=Set.Icc 0 (rhoC M):=by
    rw [densityOp,spectrum.smul_eq_smul _ _ hh,full_real_spectrum]
    ext x;constructor
    · rintro ⟨a,ha,rfl⟩
      change 0≤rhoC M*a ∧ rhoC M*a≤rhoC M
      exact ⟨mul_nonneg hc.le ha.1,mul_le_of_le_one_right hc.le ha.2⟩
    · intro hx
      exact ⟨x/rhoC M,⟨div_nonneg hx.1 hc.le,(div_le_one hc).mpr hx.2⟩,by change rhoC M*(x/rhoC M)=x;field_simp [hc.ne']⟩
  rw [←hsp.spectrumRestricts.algebraMap_image,hR]
  rfl

theorem never_saturated (M:Model) (f:Hilb) (hf:f≠0):
    0<(inner ℂ f (densityOp M f)).re ∧ (inner ℂ f (densityOp M f)).re<rhoC M*‖f‖^2:=by
  have hh:=strict_density f hf
  have hc:0<rhoC M:=by unfold rhoC;positivity [pi_pos,M.G_pos,M.γ_pos,M.lam_pos]
  have he:(inner ℂ f (densityOp M f)).re=rhoC M*(inner ℂ f (dimensionlessDensity f)).re:=by
    change (inner ℂ f ((rhoC M) • (dimensionlessDensity f))).re=_
    rw [←Complex.coe_smul,inner_smul_right];simp
  rw [he]
  exact ⟨mul_pos hc hh.1,mul_lt_mul_of_pos_left hh.2 hc⟩

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.physical_density_spectrum
#print axioms LQG.Phenomenology.QuantumDensity.never_saturated
