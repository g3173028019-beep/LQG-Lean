import LQG.SpinFoam.MismatchCertificate
import LQG.SpinFoam.OffShellSuppression

/-! A quantitative CP¹ gap persists for changing boundary spinors. Even if
real γ varies without bound, normalized oscillatory faces tend to zero when
one doubled spin grows and the limiting pulled-back rays mismatch. -/
namespace LQG.SpinFoam.Laplace
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section

def rayDefect (X Y:Frame)(ξ η:Spinor):ℝ:=normSq (mismatch X Y ξ η)/mismatchCost X Y ξ η

theorem rayDefect_cont (X Y:Frame):Continuous (fun p:Spinor×Spinor=>rayDefect X Y p.1 p.2):=by
  have a:Continuous (fun p:Spinor×Spinor=>normSq (mismatch X Y p.1 p.2)):=by
    unfold mismatch areaDet transport antipode;fun_prop
  have b:Continuous (fun p:Spinor×Spinor=>mismatchCost X Y p.1 p.2):=by
    unfold mismatchCost sizeSq transport antipode;fun_prop
  exact a.div b fun p=>(cost_pos X Y p.1 p.2).ne'

theorem rayDefect_bound (X Y:Frame){ξ η z:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(hz:z≠(0,0)):
    rayDefect X Y ξ η ≤ 1-lorentzRatio X Y z ξ η:=by
  have hscale:(↑(Real.sqrt (sizeSq z))⁻¹:ℂ)≠0:=ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (sizeSq_pos hz)).ne')
  have H:=quantitative_gap_unit X Y hx hy (unitRay_norm hz)
  rw [unitRay,lorentzRatio_projective X Y hscale] at H
  exact (div_le_iff₀ (cost_pos ..)).mpr (H.trans_eq (mul_comm ..))

theorem raw_bound_given (X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(q:ℝ)(hq:0 ≤ q)
    (H:∀z:Spinor,z≠(0,0) → lorentzRatio X Y z ξ η ≤ q^2)(γ:ℝ)(n:ℕ):
    ‖∫z:ℂ,chartDensity γ n X Y ξ η z‖ ≤ q^n*(∫z:ℂ,pairMass X Y z) :=by
  have ker(z:ℂ): ‖eprlIntegrand γ n X Y (chart z) ξ η‖ ≤ q^n := by
    apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hq _)).mp
    rw [←normSq_eq_norm_sq,eprlIntegrand_normSq,←pow_mul,mul_comm n 2,pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..)) (H _ (chart_ne _)) n
  rw [←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (propagator_absolutely_integrable γ n X Y hx hy).norm ((frame_pair_integrable X Y).const_mul (q^n))
  intro z
  have p:=mul_pos (sizeSq_pos (transport_ne_zero X (chart_ne z))) (sizeSq_pos (transport_ne_zero Y (chart_ne z)))
  change ‖chartDensity γ n X Y ξ η z‖ ≤ q^n*pairMass X Y z
  rw [chartDensity,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos p,pairMass,←frame_length_form,←frame_length_form,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (ker z) (inv_nonneg.mpr p.le)

private theorem cap_scalar {d:ℝ} (hd:0<d) {u:ℕ→ℝ}(hu:Tendsto u atTop (𝓝 d)):
    ∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀ᶠ m in atTop,1-u m ≤ q^2:=by
  let δ:ℝ:=min (d/2) (1/2)
  have d0:0 < δ:=lt_min (half_pos hd) (by norm_num)
  have d1:δ ≤ (1:ℝ)/2:=min_le_right _ _
  have lt:δ < d:=(min_le_left (d/2) ((1:ℝ)/2)).trans_lt (half_lt_self hd)
  let q:=Real.sqrt (1-δ)
  have hq:0 ≤ q:=Real.sqrt_nonneg _
  have qs:q^2=1-δ:=Real.sq_sqrt (by linarith only [d1])
  refine ⟨q,hq,by nlinarith only [qs,d0,hq],?_⟩
  filter_upwards [hu.eventually_const_lt lt] with m h
  linarith only [h,qs]

private theorem eventual_cap (X Y:Frame){ξ η:ℕ→Spinor}{a b:Spinor}
    (hx:∀m,sizeSq (ξ m)=1)(hy:∀m,sizeSq (η m)=1)
    (la:Tendsto ξ atTop (𝓝 a))(lb:Tendsto η atTop (𝓝 b))(hm:mismatch X Y a b≠0):
    ∃q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀ᶠ m in atTop,∀z:Spinor,z≠(0,0) → lorentzRatio X Y z (ξ m) (η m) ≤ q^2:=by
  have d:0 < rayDefect X Y a b:=div_pos (normSq_pos.mpr hm) (cost_pos X Y a b)
  let T:Spinor×Spinor→ℝ:=fun w=>rayDefect X Y w.1 w.2
  let U:ℕ→Spinor×Spinor:=fun m=>(ξ m,η m)
  have hU:Tendsto U atTop (𝓝 (a,b)):=la.prodMk_nhds lb
  have hT:Tendsto T (𝓝 (a,b)) (𝓝 (T (a,b))):=(rayDefect_cont X Y).tendsto (a,b)
  have hu:Tendsto (T ∘ U) atTop (𝓝 (T (a,b))):=hT.comp hU
  obtain ⟨q,hq,q1,E⟩:=cap_scalar (d:=T (a,b)) (u:=T ∘ U) d hu
  refine ⟨q,hq,q1,?_⟩
  filter_upwards [E] with m h
  intro z hz
  change 1-rayDefect X Y (ξ m) (η m) ≤ q^2 at h
  exact (le_sub_comm.mp (rayDefect_bound X Y (ξ:=ξ m) (η:=η m) (z:=z) (hx m) (hy m) hz)).trans h

private theorem normalized_bound (X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(q:ℝ)(hq:0 ≤ q)
    (H:∀z:Spinor,z≠(0,0) → lorentzRatio X Y z ξ η ≤ q^2)(γ:ℝ)(k:ℕ):
    ‖physicalFace γ k X Y ξ η‖ ≤ ((k:ℝ)*q^k+q^k)*((∫z:ℂ,pairMass X Y z)/Real.pi):=by
  have B:=raw_bound_given X Y hx hy q hq H γ k
  have W:(k:ℂ)+1=↑((k:ℝ)+1):=by norm_cast
  simp only [physicalFace,norm_mul,coherentPhase_norm,W,norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
  apply (mul_le_mul_of_nonneg_left B (by positivity)).trans_eq;ring

theorem moving_face_decay (X Y:Frame){ξ η:ℕ→Spinor}{a b:Spinor}
    (hx:∀m,sizeSq (ξ m)=1)(hy:∀m,sizeSq (η m)=1)
    (la:Tendsto ξ atTop (𝓝 a))(lb:Tendsto η atTop (𝓝 b))(hm:mismatch X Y a b≠0)
    (γ:ℕ→ℝ)(n:ℕ→ℕ)(hn:Tendsto n atTop atTop):
    Tendsto (fun m:ℕ=>physicalFace (γ m) (n m) X Y (ξ m) (η m)) atTop (𝓝 0) :=by
  obtain ⟨q,hq,q1,E⟩:=eventual_cap X Y hx hy la lb hm
  let C:ℝ:=(∫z:ℂ,pairMass X Y z)/Real.pi
  have L0:Tendsto (fun k:ℕ=>((k:ℝ)*q^k+q^k)*C) atTop (𝓝 0):=by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one hq q1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hq q1)).mul_const C
  apply squeeze_zero_norm' (a:=fun m:ℕ=>((n m:ℝ)*q^(n m)+q^(n m))*C)
  · filter_upwards [E] with m h
    exact normalized_bound X Y (hx m) (hy m) q hq h (γ m) (n m)
  · exact L0.comp hn

#print axioms rayDefect_bound
#print axioms moving_face_decay
end
end LQG.SpinFoam.Laplace
