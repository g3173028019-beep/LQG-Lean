import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Pointwise central-limit profile in the projective coordinate chart of
SU(2). For a spinor of unit Bloch normal ν, the north-chart rotation
(I+i x·σ)/√(1+|x|²) has diagonal matrix coefficient
(1+i x·ν)/√(1+|x|²). Symmetric powers raise this coefficient to the
integer spin label. Closure cancels the linear phase; the quadratic form is
anisotropic and retains the actual labels and directions. This local
statement does not exchange the large-spin limit with the full Haar integral. -/
namespace LQG.Geometry.CoherentGaussianChart
noncomputable section
open Finset Complex Filter
open scoped Topology BigOperators
variable {ι:Type*}

/-- Exact finite Taylor formula with a continuous third-order remainder.
It also allows complex directions, needed before the imaginary contractions
are evaluated. -/
theorem product_jet (s:Finset ι) (a:ι→ℂ) :
    ∃ R:ℂ→ℂ, Continuous R ∧ ∀t:ℂ,
      (∏i∈s,(1+t*a i)) =
      1+t*(∑i∈s,a i)+t^2*((∑i∈s,a i)^2-(∑i∈s,(a i)^2))/2+t^3*R t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,continuous_const,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R,hR,h⟩:=ih
    let A:=∑j∈s,a j
    let B:ℂ:=(A^2-(∑j∈s,(a j)^2))/2
    refine ⟨fun t=>(1+t*a i)*R t+a i*B,?_,?_⟩
    · exact ((continuous_const.add (continuous_id.mul continuous_const)).mul hR).add continuous_const
    · intro t
      rw [prod_insert hi,sum_insert hi,sum_insert hi,h t]
      unfold B A
      ring

def scale (n:ℕ) : ℂ := (((Real.sqrt (n:ℝ))⁻¹:ℝ):ℂ)

theorem scale_zero : Tendsto scale atTop (𝓝 0) := by
  have h:Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [scale,Complex.ofReal_zero] using h.ofReal

theorem scale_normalization {n:ℕ} (hn:n≠0) : (n:ℂ)*(scale n)^2=1 := by
  have hh : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h:(n:ℝ)*((Real.sqrt (n:ℝ))⁻¹)^2=1 := by rw [inv_pow,Real.sq_sqrt hh.le,mul_inv_cancel₀ hh.ne']
  exact_mod_cast h

theorem numerator_gaussian (s:Finset ι) (c:ι→ℝ) (hclosed:(∑i∈s,c i)=0) :
    Tendsto (fun n:ℕ=>(∏i∈s,(1+scale n*(I*(c i:ℂ))))^n) atTop
      (𝓝 ((Real.exp ((∑i∈s,(c i)^2)/2):ℝ):ℂ)) := by
  let a:ι→ℂ:=fun i=>I*(c i:ℂ)
  have hA:(∑i∈s,a i)=0 := by
    simp only [a,←Finset.mul_sum,←Complex.ofReal_sum,hclosed,Complex.ofReal_zero,mul_zero]
  have hB:(∑i∈s,(a i)^2) = -(((∑i∈s,(c i)^2):ℝ):ℂ) := by
    simp only [a,mul_pow,I_sq,neg_one_mul,Finset.sum_neg_distrib,Complex.ofReal_sum,Complex.ofReal_pow]
  obtain ⟨R,hR,hjet⟩:=product_jet s a
  let B:ℂ:=(((∑i∈s,(c i)^2):ℝ):ℂ)/2
  let F:ℕ→ℂ:=fun n=>(∏i∈s,(1+scale n*a i))-1
  have he(n:ℕ) (hn:n≠0):(n:ℂ)*F n=B+scale n*R (scale n) := by
    rw [F,hjet,hA,hB]
    simp only [mul_zero,zero_pow (by decide:2≠0),zero_sub,neg_neg,add_zero]
    have h:=scale_normalization hn
    dsimp [B]
    linear_combination ((((∑i∈s,(c i)^2):ℝ):ℂ)/2 + scale n*R (scale n))*h
  have hL:Tendsto (fun n:ℕ=>(n:ℂ)*F n) atTop (𝓝 B) := by
    have h0: Tendsto (fun n:ℕ=>scale n*R (scale n)) atTop (𝓝 0) := by
      simpa only [zero_mul,Function.comp_def] using scale_zero.mul ((hR.tendsto 0).comp scale_zero)
    apply (show Tendsto (fun n=>B+scale n*R (scale n)) atTop (𝓝 B) from by simpa only [add_zero] using h0.const_add B).congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (he n hn).symm
  have hP:=Complex.tendsto_one_add_pow_exp_of_tendsto hL
  have eB:B=((((∑i∈s,(c i)^2)/2):ℝ):ℂ) := by simp [B]
  rw [eB,←Complex.ofReal_exp] at hP
  simpa only [F,add_sub_cancel,a] using hP

private theorem sqrt_pow_nat {x:ℝ} (hx:0≤x) (k:ℕ) :
    Real.sqrt (x^k)=(Real.sqrt x)^k := by
  apply (Real.sqrt_eq_iff_eq_sq (pow_nonneg hx _) (pow_nonneg (Real.sqrt_nonneg _) _)).2
  rw [←pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hx]

/-- One common chart denominator for all the constituent spinors. -/
def chart (s:Finset ι) (c:ι→ℝ) (q:ℝ) (n:ℕ) :=
  (∏i∈s,(1+scale n*(I*(c i:ℂ)))) / (((Real.sqrt (1+q/(n:ℝ)):ℝ):ℂ)^s.card)

theorem chart_gaussian (s:Finset ι) (c:ι→ℝ) (q:ℝ) (hq:0≤q)
    (hc:(∑i∈s,c i)=0) :
    Tendsto (fun n:ℕ=>(chart s c q n)^n) atTop
      (𝓝 ((Real.exp (-((s.card:ℝ)*q-(∑i∈s,(c i)^2))/2):ℝ):ℂ)) := by
  have hs(n:ℕ):0≤1+q/(n:ℝ) := by positivity
  have hD:Tendsto (fun n:ℕ=>(Real.sqrt (1+q/(n:ℝ)))^n) atTop (𝓝 (Real.exp (q/2))) := by
    simpa only [←sqrt_pow_nat (hs _),Real.exp_half] using
      (Real.continuous_sqrt.tendsto _).comp (Real.tendsto_one_add_div_pow_exp q)
  have hDc:=((hD.pow s.card).ofReal)
  have hZ:(((Real.exp (q/2))^s.card:ℝ):ℂ)≠0 := by exact_mod_cast pow_ne_zero _ (Real.exp_pos _).ne'
  have hh := (numerator_gaussian s c hc).div hDc hZ
  convert hh using 1
  · funext n
    simp only [chart,div_pow,Complex.ofReal_pow]
    rw [←pow_mul, Nat.mul_comm s.card n, pow_mul]
  · congr 1
    rw [←Complex.ofReal_div,←Real.exp_natCast_mul,←Real.exp_sub]
    congr 2
    ring

/-- A heterogeneous integer label m_i is m_i fundamental spin slots. The
quadratic damping is the sum of transverse squared directions with their actual
multiplicities, not a function only of the total area. -/
theorem weighted_chart_gaussian [Fintype ι] (m:ι→ℕ) (c:ι→ℝ) (q:ℝ) (hq:0≤q)
    (hc:(∑i,(m i:ℝ)*c i)=0) :
    Tendsto (fun n:ℕ=>((∏i,(1+scale n*(I*(c i:ℂ)))^(m i))/
      (((Real.sqrt (1+q/(n:ℝ)):ℝ):ℂ)^(∑i,m i)))^n) atTop
      (𝓝 ((Real.exp (-(∑i,(m i:ℝ)*(q-(c i)^2))/2):ℝ):ℂ)) := by
  classical
  let t:(Σi,Fin (m i))→ℝ := fun p=>c p.1
  have hc':(∑p,t p)=0 := by simpa only [t,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hc
  have h:=chart_gaussian (univ:Finset (Σi,Fin (m i))) t q hq hc'
  simp only [chart,t,Fintype.prod_sigma,Fintype.sum_sigma,Finset.prod_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_sigma,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum] at h
  convert h using 2
  congr 3
  rw [Finset.sum_mul]
  simp only [mul_sub,Finset.sum_sub_distrib]

#print axioms product_jet
#print axioms numerator_gaussian
#print axioms weighted_chart_gaussian
end
end LQG.Geometry.CoherentGaussianChart
