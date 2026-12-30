import LQG.Phenomenology.HybridMSOriginalOddEnergyRepair
import LQG.Phenomenology.HybridMSOriginalSourceRangeRepair
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Original bounded Λ₀Q^(-1/2) in the actual Q edge representation
and its true minimum-volume normalization identity. This is the
original spectral cross-domain M(g)=-h₁ proof expressed in the
equivalent edge coordinates. The source pairing on the literal domain
is separated explicitly from the endpoint it implies. -/
namespace LQG.Phenomenology.HybridMSOriginalOddBoundedMapRepair
open HybridMSOriginalEnergyRepair (Geo)
open HybridMSOriginalOddEnergyRepair (Rrow actual_odd_energy_bound)
open HybridMSOriginalCompactMapRepair (geo_sq geo_summable edgeSource)
open HybridMSOriginalSourceRangeRepair (original_source_dense_range)
open scoped ENNReal InnerProductSpace Topology
open Filter
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def Rvector (e : Geo) : Geo :=
  ⟨Rrow e,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (actual_odd_energy_bound e (geo_summable e)).1)⟩

noncomputable def Rlinear : Geo→ₗ[ℂ]Geo where
  toFun := Rvector
  map_add' e f := by
    apply lp.ext
    funext n
    cases n with
    | zero =>
      change Rrow ((e+f):Geo) 0 = Rrow e 0 + Rrow f 0
      simp only [Rrow,add_zero]
    | succ n =>
      change Rrow ((e+f):Geo) (n+1) = Rrow e (n+1) + Rrow f (n+1)
      simp only [Rrow,FunLike.coe_add,Pi.add_apply]
      ring
  map_smul' a e := by
    apply lp.ext
    funext n
    cases n with
    | zero => simp [Rvector,Rrow]
    | succ n =>
      change Rrow (a • e) (n+1)=a • Rrow e (n+1)
      simp only [Rrow,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
      ring

lemma Rvector_norm (e : Geo) : ‖Rvector e‖≤2*‖e‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [←geo_sq,mul_pow,←geo_sq e,show (2:ℝ)^2=4 by norm_num]
  exact (actual_odd_energy_bound e (geo_summable e)).2

/-- Genuine bounded Λ₀Q^-1/2 with norm at most 2: constructed on the
actual edge Hilbert representation, not assumed as a spectral model. -/
noncomputable def R : Geo→L[ℂ]Geo :=
  Rlinear.mkContinuous 2 Rvector_norm
theorem actual_R_norm : ‖R‖≤2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) Rvector_norm

noncomputable def probe (c : ℝ) : Geo :=
  lp.single (E:=fun _ :ℕ=>ℂ) 2 0 (Real.sqrt (c/2):ℂ)

/-- The original minimum-volume generalized constant reduced column
has exactly one nonzero edge with this norm. The actual bounded odd
map sends it to i√c times the genuine first physical volume basis. -/
theorem actual_R_probe (c : ℝ) (hc : 0<c) :
    R (probe c)=lp.single (E:=fun _ :ℕ=>ℂ) 2 1 (Complex.I*(Real.sqrt c:ℂ)) := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change 0=lp.single (E:=fun _ :ℕ=>ℂ) 2 1 (Complex.I*(Real.sqrt c:ℂ)) 0
    rw [lp.single_apply_ne _ _ _ (by decide : (0:ℕ)≠1)]
  | succ n =>
    change Rrow (probe c) (n+1)=_
    by_cases hn : n=0
    · subst n
      have hs : 0<Real.sqrt (1/2:ℝ) := Real.sqrt_pos.2 (by norm_num)
      have hsc : (Real.sqrt (1/2:ℝ):ℂ)≠0 := by exact_mod_cast hs.ne'
      rw [Rrow,probe,lp.single_apply_ne _ _ _ (by decide : (0+1:ℕ)≠0),
        lp.single_apply_self,lp.single_apply_self]
      simp only [Nat.cast_zero,zero_add,Real.sqrt_one,Complex.ofReal_one,zero_div,zero_add,mul_one]
      rw [show c/2=c*(1/2) by ring,Real.sqrt_mul hc.le,Complex.ofReal_mul]
      field_simp [hsc]
    · rw [Rrow,probe,lp.single_apply_ne _ _ _ (by omega : n+1≠0),
        lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ (by omega : n+1≠1)]
      simp

/-- Actual edge-space normalization functional of the first physical
geometry site. It is the earlier original minimum-volume inverse-half
functional, expressed without ever treating the non-Hilbert constant
reduced column as a genuine geometry vector. -/
noncomputable def MfromEdge (c : ℝ) (w : Geo) : ℂ :=
  (Complex.I*(Real.sqrt c:ℂ))⁻¹*⟪probe c,w⟫_ℂ

/-- On the actual literal inverse-domain source pairing, the genuine
minimum-volume normalization is precisely -h₁. The proof uses the
actual dense source map and actual first-edge R image, not the desired
endpoint identity as an assumption. -/
theorem actual_M_from_edge (c D : ℝ) (hc : 0<c) (hD : 0<D) (h w : Geo)
    (hsource : ∀ f : Geo,⟪edgeSource c D 0 hc.le hD f,w⟫_ℂ=
      ⟪R (edgeSource c D 0 hc.le hD f),h⟫_ℂ) :
    MfromEdge c w=-h 1 := by
  have hr := original_source_dense_range c D hc hD
  have he : ⟪probe c,w⟫_ℂ=⟪R (probe c),h⟫_ℂ := by
    apply hr.induction_on (probe c) (p:=fun v : Geo => ⟪v,w⟫_ℂ=⟪R v,h⟫_ℂ)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact hsource
  have hs : (Real.sqrt c:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  unfold MfromEdge
  rw [he,actual_R_probe c hc,lp.inner_single_left,RCLike.inner_apply]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  field_simp [hs,Complex.I_ne_zero]
  <;> ring

#print axioms actual_R_norm
#print axioms actual_R_probe
#print axioms actual_M_from_edge
end LQG.Phenomenology.HybridMSOriginalOddBoundedMapRepair
