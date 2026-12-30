import LQG.SpinFoam.BoostMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! An all-spin, integrable envelope for the *azimuthally projected*
Cartan boost. For n≥2 no power of the representation dimension is lost:
the radially integrated envelope is  ≤ 16/[(n+2)c], c=2(cosh r−1). -/
namespace LQG.SpinFoam.Magnetic
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def productSize (c t:ℝ):ℝ:=(1+t)^2+c*t
def radialCap (c:ℝ)(n:ℕ)(t:ℝ):ℝ:=(1+t)^n/(productSize c t*(√(productSize c t))^n)

theorem productSize_pos {c t:ℝ}(hc:0 ≤ c)(ht:0 ≤ t):0 < productSize c t := by unfold productSize;positivity

theorem cap_factor {c t:ℝ}(hc:0 ≤ c)(ht:0 ≤ t)(n:ℕ):
    radialCap c n t=((1+t)^2*(1+c*t/(1+t)^2)^(((n:ℝ)+2)/2))⁻¹ :=by
  let x:=1+c*t/(1+t)^2
  have h1:0 < 1+t:=by linarith
  have x0:0 < x:=by unfold x;positivity
  have hP:productSize c t=(1+t)^2*x:=by unfold productSize x;field_simp <;> ring
  have sP:√(productSize c t)=(1+t)*√x:=by rw [hP,sqrt_mul (sq_nonneg _),sqrt_sq h1.le]
  have powid:x*(√x)^n=x^(((n:ℝ)+2)/2):=by
    rw [sqrt_eq_rpow,←rpow_mul_natCast x0.le,show ((n:ℝ)+2)/2=1 + (1/2)*(n:ℝ) by ring, rpow_add x0,rpow_one]
  change radialCap c n t=((1+t)^2*x^(((n:ℝ)+2)/2))⁻¹
  rw [←powid,radialCap,sP,hP,mul_pow];field_simp [h1.ne',x0.ne',(sqrt_pos.mpr x0).ne'] <;> ring

/-- The rational majorant treats the two antipodal caps equally, including the whole tail. -/
theorem cap_majorant {c t:ℝ}(hc:0 < c)(ht:0 ≤ t){n:ℕ}(hn:2 ≤ n):
    let K:=((n:ℝ)+2)*c/8
    radialCap c n t  ≤  ((1+K*t)^2)⁻¹+((t+K)^2)⁻¹ :=by
  let K:=((n:ℝ)+2)*c/8
  let p:=((n:ℝ)+2)/4
  let u:=c*t/(1+t)^2
  have h1:0 < 1+t:=by linarith
  have hK:0 < K:=by dsimp [K];positivity
  have hu:0 ≤ u:=by dsimp [u];positivity
  have hp:1 ≤ p:=by
    dsimp [p]; rw [le_div_iff₀ (by norm_num)];have HH:(2:ℝ) ≤ n:=by exact_mod_cast hn
    linarith
  have ber:=one_add_mul_self_le_rpow_one_add (show -1 ≤ u by linarith) hp
  have J:((1+t)*(1+p*u))^2  ≤  (1+t)^2*(1+u)^(((n:ℝ)+2)/2):=by
    rw [mul_pow,show ((n:ℝ)+2)/2=p*(2:ℕ) by dsimp [p] <;> ring,Real.rpow_mul_natCast (by linarith)];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ber _) (sq_nonneg _)
  rw [cap_factor hc.le ht]
  change ((1+t)^2*(1+u)^(((n:ℝ)+2)/2))⁻¹  ≤  _
  have hp0:0 ≤ p:=by linarith
  have hL:0 < (1+t)*(1+p*u):=by positivity
  apply ((inv_anti₀ (sq_pos_of_pos hL) J)).trans
  have factor:(1+t)*(1+p*u)=(1+t)+2*K*t/(1+t):=by unfold u p K;field_simp [h1.ne'] <;> ring
  by_cases low:t ≤ 1
  · have HL:1+K*t ≤ (1+t)*(1+p*u):=by rw [factor,←sub_le_iff_le_add',le_div_iff₀ h1];nlinarith [mul_nonneg (mul_nonneg hK.le ht) (sub_nonneg.mpr low)]
    exact (inv_anti₀ (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) HL 2)).trans (le_add_of_nonneg_right (by positivity))
  · have HL:t+K ≤ (1+t)*(1+p*u):=by rw [factor,←sub_le_iff_le_add',le_div_iff₀ h1];nlinarith [mul_nonneg hK.le (sub_nonneg.mpr (le_of_not_ge low))]
    exact (inv_anti₀ (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) HL 2)).trans (le_add_of_nonneg_left (by positivity))

private theorem invsq_affine {a b:ℝ}(ha:0 < a)(hb:0 < b):
    IntegrableOn (fun t:ℝ=>((a+b*t)^2)⁻¹) (Ioi 0) ∧ ∫t in Ioi (0:ℝ),((a+b*t)^2)⁻¹=1/(a*b) :=by
  let S:=fun t:ℝ=> -(b⁻¹*(a+b*t)⁻¹)
  have d(t:ℝ)(ht:t∈Ici (0:ℝ)):HasDerivAt S (((a+b*t)^2)⁻¹) t:=by
    have T:0 ≤ t:=ht
    have nz:a+b*t≠0:=by positivity
    have hh:=(((((hasDerivAt_id' t).const_mul b).const_add a).inv nz).const_mul b⁻¹).neg
    convert hh using 1  <;> first | rfl | (field_simp [hb.ne',nz] <;> ring)
  have L:Tendsto S atTop (𝓝 0):=by
    have lt:Tendsto (fun t:ℝ=>a+b*t) atTop atTop:=tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hb)
    simpa [S] using (lt.inv_tendsto_atTop.const_mul b⁻¹).neg
  have H:=integrableOn_Ioi_deriv_of_nonneg' d (fun t _ =>by positivity) L
  refine ⟨H,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d H L];simp [S,div_eq_mul_inv,mul_comm]

theorem integrated_cap {c:ℝ}(hc:0 < c){n:ℕ}(hn:2 ≤ n):
    ∫t in Ioi (0:ℝ), radialCap c n t  ≤  16/(((n:ℝ)+2)*c) := by
  let K:=((n:ℝ)+2)*c/8
  have hk:0 < K:=by dsimp [K];positivity
  obtain ⟨iA,A⟩:=invsq_affine zero_lt_one hk
  obtain ⟨iB,B⟩:=invsq_affine hk zero_lt_one
  simp only [one_mul] at iB B
  calc
    _  ≤  ∫t in Ioi (0:ℝ),((1+K*t)^2)⁻¹+((K+t)^2)⁻¹ := by
      have h0 : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0 ≤ radialCap c n t:=by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have ht':0 ≤ t:=le_of_lt ht
        have hh:=productSize_pos hc.le ht'
        unfold radialCap;positivity
      apply integral_mono_of_nonneg h0 (iA.add iB)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      change radialCap c n t ≤ ((1+K*t)^2)⁻¹+((K+t)^2)⁻¹
      rw [add_comm K t];exact cap_majorant hc (le_of_lt ht) hn
    _ = _ := by rw [integral_add iA iB,A,B];dsimp [K];field_simp <;> ring

#print axioms cap_majorant
#print axioms integrated_cap
end
end LQG.SpinFoam.Magnetic
