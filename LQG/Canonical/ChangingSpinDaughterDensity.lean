import LQG.Canonical.ChangingSpinDaughterBound
import LQG.Canonical.ChangingSpinPoissonDomination

/-! No eigenvalue atom or singular-continuous component for the actual adjacent
spin-3/2 states. The conclusion is local in energy and follows from the
entire-tree resolvent, without declaring these states bare-graph cyclic. -/
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open MeasureTheory Set Filter PoissonOrder
open scoped Topology
theorem ac_of_local_poisson (μ:Measure ℝ) [IsFiniteMeasure μ]
    (h:∀c:ℝ,∃K:ℝ,∀ᶠ r in 𝓝[>] (0:ℝ),response μ r c≤K) : μ≪volume:=by
  intro s hs
  let E:=fun n:ℕ=>{x:ℝ | x∈s ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),response μ r x≤(n:ℝ)}
  have cover:s⊆⋃n,E n:=by
    intro x hx;obtain ⟨K,hK⟩:=h x;obtain ⟨n,hn⟩:=exists_nat_ge K
    exact mem_iUnion.mpr ⟨n,hx,hK.mono fun r hr=>hr.trans hn⟩
  refine measure_mono_null cover (measure_iUnion_null ?_)
  intro n
  have vol:(volume:Measure ℝ) (E n)=0:=measure_mono_null (fun x hx=>hx.1) hs
  have le:=subset_dom μ (Nat.cast_nonneg n) (E n) (fun x hx=>hx.2)
  simpa only [Measure.smul_apply,smul_eq_mul,vol,mul_zero,nonpos_iff_eq_zero] using le
theorem bare_top (g:ℝ) (ν:Measure ℝ) (j:Stieltjes g ν) (x r:ℝ) (hr:0<r):
    response ν r x≤1/dn:=by
  obtain ⟨v,hv,e⟩:=j x r hr
  change (∫t,poisson x r t ∂ν)≤_
  rw [←e];apply (le_div_iff₀ (show 0<dn by unfold dn;positivity)).mpr
  have A:=disk g (by simp [spectralZ,hr.ne']) hv
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_left (Complex.im_le_norm (v [])) (show 0≤dn by unfold dn;positivity)).trans A.le
def localFactor (g x:ℝ) (n:ℕ):ℝ:=((n:ℝ)+1)*(|x|+1+|d g|+2*dn)
theorem bounded_factor (g x r:ℝ) (hr:0<r) (small:r≤1) (n:ℕ):
    factor g x r n≤localFactor g x n:=by
  have d1:=norm_add_le (x:ℂ) ((r:ℂ)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr] at d1
  have d2:=norm_sub_le (spectralZ x r) (d g:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at d2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖spectralZ x r-(d g:ℂ)‖+2*dn≤|x|+1+|d g|+2*dn
  change ‖spectralZ x r‖≤|x|+r at d1;linarith only [d1,d2,small]
theorem daughter_ac (g:ℝ) (n:ℕ) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (h:WordLaw.StieltjesAt g (daughter n) μ) : μ≪volume:=by
  obtain ⟨ν,j,_⟩:=physical_bare_law g
  apply ac_of_local_poisson μ;intro x
  let L:=localFactor g x n;let K:=(2+2*L^2*(1/dn))/U^2
  refine ⟨K,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  have T:=daughter_response g x r hr.1 n μ ν h j
  have f0:0≤factor g x r n:=by unfold factor dn;positivity
  have B:=bounded_factor g x r hr.1 hr.2 n
  have f2:(factor g x r n)^2≤L^2:=sq_le_sq' (by change -localFactor g x n≤factor g x r n;linarith only [f0,B]) B
  have z:=bare_top g ν j x r hr.1
  have dn0:0≤1/dn:=by unfold dn;positivity
  have p':2*(factor g x r n)^2*response ν r x≤2*L^2*(1/dn):=calc
    _≤2*(factor g x r n)^2*(1/dn):=mul_le_mul_of_nonneg_left z (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right (by linarith only [f2]) dn0
  apply (le_div_iff₀ (sq_pos_of_pos U_pos)).mpr
  change U^2*response μ r x≤2*r+2*(factor g x r n)^2*response ν r x at T
  linarith only [T,hr.2,p',show response μ r x*U^2=U^2*response μ r x by ring]
theorem daughter_law (g:ℝ) (n:ℕ) :
    ∃μ:ProbabilityMeasure ℝ,WordLaw.StieltjesAt g (daughter n) μ ∧ (μ:Measure ℝ)≪volume:=by
  obtain ⟨μ,h⟩:=WordLaw.exists_law g (daughter n)
  exact ⟨μ,h,daughter_ac g n μ h⟩
#print axioms daughter_ac
#print axioms daughter_law
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
