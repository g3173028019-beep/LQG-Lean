import LQG.SpinFoam.FresnelGaussian
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Positive-damping continuation never jumps between the two
metaplectic square roots. This is a right-limit result and does not
require choosing the principal square root of a full determinant. -/
namespace LQG.SpinFoam.Fresnel
open Complex Set Filter
open scoped Topology
noncomputable section
theorem abel_branch(f:ℝ→ℂ){b:ℂ}(ne:b≠0)(cf:ContinuousOn f (Ioi 0))
    (ltwo:Tendsto (fun t=>f t^2) (𝓝[>] 0) (𝓝 b)):
    ∃a:ℂ,a^2=b ∧ Tendsto f (𝓝[>] 0) (𝓝 a):=by
  let u:ℝ→ℂ:=fun t=>f t^2/b
  let c:ℝ→ℂ:=fun t=>u t^(1/2:ℂ)
  have ulim:Tendsto u (𝓝[>] 0) (𝓝 1):=by simpa only [u,div_self ne] using ltwo.div_const b
  have rlim:Tendsto (fun t=>(u t).re) (𝓝[>] 0) (𝓝 1):=Complex.continuous_re.continuousAt.tendsto.comp ulim
  have pos:∀ᶠ t in 𝓝[>] (0:ℝ),0<(u t).re:=rlim.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨η,ηp,small⟩:∃η∈Ioi (0:ℝ),Ioo 0 η ⊆ {t|0<(u t).re}:=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 by norm_num)).mp pos
  let U:=Ioo 0 η
  have p{t}(ht:t∈U):0<(u t).re:=small ht
  have nz{t}(ht:t∈U):u t≠0:=by intro h;have hp:=p ht;rw [h,zero_re] at hp;exact lt_irrefl _ hp
  have cz{t}(ht:t∈U):c t≠0:=by
    intro z;have a:=half_square (u t);change c t^2=u t at a;rw [z,zero_pow (by decide)] at a;exact nz ht a.symm
  have cf':ContinuousOn f U:=cf.mono (fun _ h=>h.1)
  have cu:ContinuousOn u U:=(cf'.pow 2).div_const b
  have cc:ContinuousOn c U:=fun t ht=>(continuousAt_cpow_const ((Complex.mem_slitPlane_iff).mpr (Or.inl (p ht)))).comp_continuousWithinAt (cu t ht)
  let r:ℂ:=b^(1/2:ℂ)
  let k:ℝ→ℂ:=fun t=>f t / c t
  have cc':ContinuousOn k U:=cf'.div cc (fun t ht=>cz ht)
  have ksq{t}(ht:t∈U):k t ^ 2=b:=by
    dsimp only [k];rw [div_pow];change f t^2/((u t)^(1/2:ℂ))^2=b
    rw [half_square];apply (div_eq_iff (nz ht)).mpr;dsimp [u];field_simp [ne]
  have into:MapsTo k U ({r,-r}:Set ℂ):=by
    intro t ht;have h: k t^2=r^2:=(ksq ht).trans (half_square b).symm
    simpa only [mem_insert_iff,mem_singleton_iff] using (sq_eq_sq_iff_eq_or_eq_neg.mp h)
  have hp:0<η:=ηp
  have center:η/2∈U:=⟨by linarith,by linarith⟩
  have same{t}(ht:t∈U):k t=k (η/2):=isPreconnected_Ioo.constant_of_mapsTo (Set.toFinite ({r,-r}:Set ℂ)).isDiscrete cc' into ht center
  have clim:Tendsto c (𝓝[>] 0) (𝓝 1):=by
    have z:Tendsto (fun z:ℂ=>z^(1/2:ℂ)) (𝓝 1) (𝓝 ((1:ℂ)^(1/2:ℂ))):=continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
    simpa only [c,Function.comp_def,Complex.one_cpow] using z.comp ulim
  refine ⟨k (η/2),ksq center,?_⟩
  have equality:f=ᶠ[𝓝[>] 0] fun t=>k (η/2)*c t:=by
    filter_upwards [Ioo_mem_nhdsGT hp] with t ht
    exact (div_eq_iff (cz ht)).mp (same ht)
  exact (show Tendsto (fun t=>k (η/2)*c t) (𝓝[>] 0) (𝓝 (k (η/2))) by simpa only [mul_one] using clim.const_mul (k (η/2))).congr' equality.symm
#print axioms abel_branch
end
end LQG.SpinFoam.Fresnel
