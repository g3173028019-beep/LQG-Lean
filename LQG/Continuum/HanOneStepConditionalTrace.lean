import LQG.Continuum.HanTransferRows
/-! A genuine one-layer nuclear bound needs *two independent half-edge
integrations*. A real signed spatial weight is permitted, with no square
root or positive-transfer assumption; the argument averages the two
boundary features separately at fixed spatial data. -/
noncomputable section
open MeasureTheory Finset Complex
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
variable {S T J:Type*}[MeasurableSpace S][MeasurableSpace T][Fintype J]
variable {μ:Measure S}{ν:Measure T}[SigmaFinite μ][SigmaFinite ν]
def signedFiber (W:S→ℂ)(v:J→S→T→ℂ)(j:J)(z:S×(T×T)):ℂ:=
 W z.1*(v j z.1 z.2.1*conj (v j z.1 z.2.2))
theorem two_independent_halves (W:S→ℂ)(v:J→S→T→ℂ)(j:J)(s:S):
 ∫u,signedFiber W v j (s,u) ∂ν.prod ν=W s*(Complex.normSq (∫x,v j s x ∂ν):ℝ):=by
  change (∫u:T×T,W s*(v j s u.1*conj (v j s u.2)) ∂ν.prod ν)=_
  rw [integral_const_mul,integral_prod_mul (μ:=ν) (ν:=ν) (fun u=>v j s u) (fun u=>conj (v j s u)),integral_conj,Complex.mul_conj]
private theorem aligned_sum (w:ℂ)(n:J→ℝ)(hn:∀j,0≤n j):
 (∑j,‖w*(n j:ℂ)‖)=‖∑j,w*(n j:ℂ)‖:=by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _),←Finset.mul_sum,←Complex.ofReal_sum]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun j _=>hn j))]
theorem conditional_diagonal_bound (W:S→ℂ)(v:J→S→T→ℂ)
 (I:∀j,Integrable (signedFiber W v j) (μ.prod (ν.prod ν))):
 (∑j,‖∫z,signedFiber W v j z ∂μ.prod (ν.prod ν)‖)≤
 ∫z,‖∑j,signedFiber W v j z‖ ∂μ.prod (ν.prod ν):=by
  let Q:=signedFiber W v;let η:=ν.prod ν
  let G:=fun j s=>∫u,Q j (s,u) ∂η
  have M(j):Integrable (G j) μ:=(I j).integral_prod_left
  have total:Integrable (fun z=>∑j,Q j z) (μ.prod η):=integrable_finsetSum _ (fun j _=>I j)
  have p(s:S):(∑j,‖G j s‖)=‖∑j,G j s‖:=by
    simp only [G,Q,η,two_independent_halves]
    exact aligned_sum (W s) _ (fun _=>Complex.normSq_nonneg _)
  have slices:∀ᵐs ∂μ,∀j,Integrable (fun u=>Q j (s,u)) η:=by
    apply (ae_all_iff.2 ?_);intro j;exact (I j).prod_right_ae
  calc (∑j,‖∫z,Q j z ∂μ.prod η‖)≤∑j,∫s,‖G j s‖ ∂μ:=by
         apply Finset.sum_le_sum;intro j _;rw [integral_prod _ (I j)];exact norm_integral_le_integral_norm _
       _=∫s,‖∑j,G j s‖ ∂μ:=by rw [←integral_finsetSum _ (fun j _=>(M j).norm)];simp_rw [p]
       _≤∫s,∫u,‖∑j,Q j (s,u)‖ ∂η ∂μ:=by
         apply integral_mono_ae (integrable_finsetSum _ (fun j _=>M j)).norm total.integral_norm_prod_left
         filter_upwards [slices] with s J
         change ‖∑j,∫u,Q j (s,u) ∂η‖≤_
         rw [←integral_finsetSum _ (fun j _=>J j)];exact norm_integral_le_integral_norm _
       _=_:=(integral_prod _ total.norm).symm
#print axioms two_independent_halves
#print axioms conditional_diagonal_bound
end LQG.Continuum.HanReflect
