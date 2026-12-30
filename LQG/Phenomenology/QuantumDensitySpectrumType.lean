import LQG.Phenomenology.QuantumDensityContinuous
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The physical density band is continuous spectrum
For every physical energy in [0,ρcrit], including both endpoints, the
operator ρ - E on the positive massless sLQC volume sector is injective
with dense, proper range. This does not by itself distinguish absolutely
continuous and singular continuous spectral measures.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Filter Set
open scoped Topology
noncomputable section

theorem band_has_no_eigenvector {a:ℝ} (ha:a∈Set.Icc 0 1) {f:Hilb}
    (he:dimensionlessDensity f=(a:ℂ) • f):f=0:=by
  by_contra hn
  obtain ⟨h₀,h₁⟩:=no_endpoint_eigenvector f hn
  obtain h|h:=ha.1.eq_or_lt
  · subst a;exact h₀ (by simpa using he)
  obtain h'|h':=ha.2.eq_or_lt
  · subst a;exact h₁ (by simpa using he)
  exact hn (interior_no_eigen h h' he)

theorem physical_band_no_eigen (M:Model) {a:ℝ} (ha:a∈Set.Icc 0 (rhoC M))
    {f:Hilb} (he:densityOp M f=(a:ℂ) • f):f=0:=by
  have hc:0<rhoC M:=by unfold rhoC;positivity [pi_pos,M.G_pos,M.γ_pos,M.lam_pos]
  have hc':(rhoC M:ℂ)≠0:=by exact_mod_cast hc.ne'
  apply band_has_no_eigenvector (a:=a/rhoC M) ⟨div_nonneg ha.1 hc.le,(div_le_one hc).2 ha.2⟩
  have h:(rhoC M:ℂ) • dimensionlessDensity f=(a:ℂ) • f:=by
    change (rhoC M) • dimensionlessDensity f=(a:ℂ) • f at he
    rw [Complex.coe_smul];exact he
  calc
    _=(rhoC M:ℂ)⁻¹ • ((rhoC M:ℂ) • dimensionlessDensity f):=by rw [smul_smul,inv_mul_cancel₀ hc',one_smul]
    _=_:=by rw [h,smul_smul,Complex.ofReal_div];congr 1;ring

def shiftedDensity (M:Model) (a:ℝ):Hilb→L[ℂ]Hilb:=
    algebraMap ℂ (Hilb→L[ℂ]Hilb) (a:ℂ)-densityOp M

theorem physical_continuous_spectrum (M:Model) {a:ℝ} (ha:a∈Set.Icc 0 (rhoC M)):
    Function.Injective (shiftedDensity M a) ∧
    (shiftedDensity M a).range.topologicalClosure=⊤ ∧
    ¬Function.Surjective (shiftedDensity M a):=by
  let T:=shiftedDensity M a
  have hk:T.ker=⊥:=by
    apply LinearMap.ker_eq_bot'.mpr
    intro f he
    change (algebraMap ℂ (Hilb→L[ℂ]Hilb) (a:ℂ)-densityOp M) f=0 at he
    rw [Algebra.algebraMap_eq_smul_one] at he
    change (a:ℂ) • f-densityOp M f=0 at he
    exact physical_band_no_eigen M ha (sub_eq_zero.mp he).symm
  have hi:Function.Injective T:=LinearMap.ker_eq_bot.mp hk
  have hp:dimensionlessDensity.IsPositive:=ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp
  have hD:IsSelfAdjoint (densityOp M):=(IsSelfAdjoint.all (rhoC M)).smul hp.isSelfAdjoint
  have hA:IsSelfAdjoint (a:ℂ):=by simp [IsSelfAdjoint]
  have hT:IsSelfAdjoint T:=by
    change IsSelfAdjoint (algebraMap ℂ (Hilb→L[ℂ]Hilb) (a:ℂ)-densityOp M)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (hA.smul (IsSelfAdjoint.one (Hilb→L[ℂ]Hilb))).sub hD
  have hAdj:T.adjoint=T:=hT.star_eq
  have hR:=T.orthogonal_ker
  rw [hAdj,hk,Submodule.bot_orthogonal_eq_top] at hR
  refine ⟨hi,hR.symm,?_⟩
  intro hsur
  have hm:(a:ℂ)∈spectrum ℂ (densityOp M):=by
    rw [physical_density_spectrum];exact ⟨a,ha,rfl⟩
  exact (spectrum.mem_iff.mp hm) (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,hsur⟩)

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.physical_continuous_spectrum
