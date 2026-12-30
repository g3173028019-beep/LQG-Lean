import LQG.Phenomenology.BianchiContractingBranch

/-! # Recovering infrared shear without dividing by a vanishing phase gap
Factoring the *difference of actual directional Hubble rates* as a
one-variable mean value derivative times b_i-b_j controls a relative
observable even as all holonomy phases vanish. It works when two legs
are identically equal as well; no division by their difference or a
uniform assumption on ratios of the three phases is needed.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

abbrev Phase3:=ℝ×ℝ×ℝ
def hDiff (M : Model) (a : Phase3) := hubbleDir M a.1 a.2.1 a.2.2 - hubbleDir M a.2.1 a.2.2 a.1
def dH (M : Model) (a : Phase3) := fderiv ℝ (hDiff M) a (1,0,0)
theorem hDiff_smooth (M : Model) : ContDiff ℝ 2 (hDiff M) := by
  unfold hDiff hubbleDir logTriadRate grad pFirst pLast
  fun_prop

theorem continuous_dH (M : Model) : Continuous (dH M) := by
  exact ((hDiff_smooth M).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem hDiff_derivative (M : Model) (x y z : ℝ) :
    HasDerivAt (fun r=>hDiff M (r,y,z)) (dH M (x,y,z)) x := by
  have hparam : HasDerivAt (fun r:ℝ=>(r,y,z)) (1,0,0) x:=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
  exact ((hDiff_smooth M).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x hparam

theorem coincident_zero (M : Model) (y z : ℝ) : hDiff M (y,y,z)=0 := by
  unfold hDiff hubbleDir logTriadRate grad pFirst pLast
  dsimp only;ring

theorem origin_slope (M : Model) : dH M (0,0,0)=1/(M.γ*M.lam) := by
  have he : (fun r=>hDiff M (r,0,0))=axisRate M :=by
    funext r;unfold hDiff;simp only [(axis_hubble M r).1,(axis_hubble M r).2.1,sub_zero]
  have hA:=((hasDerivAt_sin 0).const_mul (-M.γ/M.lam)).mul ((hasDerivAt_const (0:ℝ) 1).sub
    (((hasDerivAt_cos 0).add_const 1).const_mul (2*lorentz M)))
  have hD:=hDiff_derivative M 0 0 0
  rw [he] at hD
  rw [hD.unique hA]
  simp only [Pi.sub_apply,cos_zero,sin_zero,mul_zero,zero_mul,zero_add,add_zero,neg_zero,mul_one]
  unfold lorentz A
  field_simp [M.γ_pos.ne',M.lam_pos.ne'];ring

theorem directional_secant (M : Model) (x y z : ℝ) : ∃ c∈uIcc x y,
    hDiff M (x,y,z)=(x-y)*dH M (c,y,z) := by
  let f:=fun r=>hDiff M (r,y,z)
  have hd : Differentiable ℝ f:=fun r=>(hDiff_derivative M r y z).differentiableAt
  have h0:f y=0:=coincident_zero M y z
  rcases lt_trichotomy x y with lt|eq|gt
  · obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope f lt hd.continuous.continuousOn hd.differentiableOn
    rw [(hDiff_derivative M c y z).deriv,h0,zero_sub,eq_div_iff (sub_ne_zero.mpr lt.ne')] at he
    exact ⟨c,by rw [uIcc_of_le lt.le];exact Ioo_subset_Icc_self hc,by change f x=_;linarith⟩
  · subst x;exact ⟨y,by simp,by rw [coincident_zero,sub_self,zero_mul]⟩
  · obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope f gt hd.continuous.continuousOn hd.differentiableOn
    rw [(hDiff_derivative M c y z).deriv,h0,sub_zero,eq_div_iff (sub_ne_zero.mpr gt.ne')] at he
    exact ⟨c,by rw [uIcc_of_ge gt.le];exact Ioo_subset_Icc_self hc,by change f x=_;linarith⟩

theorem scaled_gap_limit (M : Model) {l : Filter ℝ} {x y z V : ℝ→ℝ} {C β:ℝ}
    (hx:Tendsto x l (𝓝 β)) (hy:Tendsto y l (𝓝 β)) (hz:Tendsto z l (𝓝 β))
    (hc:∀t,V t*(x t-y t)=C) :
    Tendsto (fun t=>V t*(hubbleDir M (x t) (y t) (z t)-hubbleDir M (y t) (z t) (x t))) l
      (𝓝 (C*dH M (β,β,β))) := by
  choose c hmem he using fun t=>directional_secant M (x t) (y t) (z t)
  have hct:Tendsto c l (𝓝 β):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun t=>min (x t) (y t)) (h:=fun t=>max (x t) (y t))
      (by simpa using hx.min hy) (by simpa using hx.max hy) (fun t=>(hmem t).1) (fun t=>(hmem t).2)
  have hD:=((continuous_dH M).tendsto (β,β,β)).comp (hct.prodMk_nhds (hy.prodMk_nhds hz))
  have heq (t) : V t *hDiff M (x t,y t,z t)= C*dH M (c t,y t,z t) :=by
    rw [he,←mul_assoc,hc]
  change Tendsto (fun t=>V t*hDiff M (x t,y t,z t)) l _
  simp_rw [heq]
  simpa [Function.comp_def] using hD.const_mul C

theorem scaled_directional_difference (M : Model) {l : Filter ℝ} {x y z V : ℝ→ℝ} {C:ℝ}
    (hx:Tendsto x l (𝓝 0)) (hy:Tendsto y l (𝓝 0)) (hz:Tendsto z l (𝓝 0))
    (hc:∀t,V t*(x t-y t)=C) :
    Tendsto (fun t=>V t*(hubbleDir M (x t) (y t) (z t)-hubbleDir M (y t) (z t) (x t))) l
      (𝓝 (C/(M.γ*M.lam))) := by
  simpa [origin_slope,div_eq_mul_inv] using scaled_gap_limit M hx hy hz hc

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.scaled_directional_difference
