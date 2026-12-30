import LQG.Canonical.ChangingSpinCyclicEscape
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace
theorem overlap_cut(s:Finset Word)(v x:H)(support:∀p∉s,v p=0):
    ‖inner ℂ v x‖≤‖v‖*Real.sqrt (∑p∈s,‖x p‖^2):=by
  have n:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) v
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at n
  rw [tsum_eq_sum (s:=s) (fun p hp=>by rw [support p hp,norm_zero];norm_num)] at n
  rw [lp.inner_eq_tsum,tsum_eq_sum (s:=s) (fun p hp=>by rw [support p hp,inner_zero_left])]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑p∈s,‖v p‖*‖x p‖:=Finset.sum_le_sum fun p _=>norm_inner_le_norm _ _
    _ ≤ _:=by simpa only [←n,Real.sqrt_sq (norm_nonneg _)] using Real.sum_mul_le_sqrt_mul_sqrt s (fun p=>‖v p‖) (fun p=>‖x p‖)
theorem fixed_cut_error(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](hs:Stieltjes g μ)
    (J:Cyc (clockMeasure μ)→ₗᵢ[ℂ] H)(u:Cyc (clockMeasure μ))(hu:‖u‖=1)(s:Finset Word)(a:ℝ→H)
    (unit:∀t,‖a t‖=1)(supported:∀t p,p∉s→a t p=0):
    Tendsto (fun t=>‖a t-J (wave (clockMeasure μ) t u)‖^2) (cocompact ℝ) (𝓝 2):=by
  let ψ:ℝ→H:=fun t=>J (wave (clockMeasure μ) t u)
  have hn(t):‖ψ t‖=1:=by change ‖J _‖=1;rw [J.norm_map,wave_norm,hu]
  have mass:=finite_graph_escape g μ hs J.toContinuousLinearMap u s
  have m:Tendsto (fun t=>Real.sqrt (∑p∈s,‖ψ t p‖^2)) (cocompact ℝ) (𝓝 0):=by simpa [ψ] using mass.sqrt
  have z:Tendsto (fun t=>inner ℂ (a t) (ψ t)) (cocompact ℝ) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun t=>norm_nonneg _) _ m
    intro t;simpa only [unit t,one_mul] using overlap_cut s (a t) (ψ t) (supported t)
  have re:Tendsto (fun t=>(inner ℂ (a t) (ψ t)).re) (cocompact ℝ) (𝓝 0):=Complex.continuous_re.continuousAt.tendsto.comp z
  have eq(t):‖a t-ψ t‖^2=2-2*(inner ℂ (a t) (ψ t)).re:=by rw [norm_sub_sq (𝕜:=ℂ),unit,hn];change (1:ℝ)^2-2*(inner ℂ (a t) (ψ t)).re+1^2=_;ring
  change Tendsto (fun t=>‖a t-ψ t‖^2) _ _
  simp_rw [eq];simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (re.const_mul 2)
#print axioms overlap_cut
#print axioms fixed_cut_error
end
end LQG.Canonical.ChangingSpinTree
