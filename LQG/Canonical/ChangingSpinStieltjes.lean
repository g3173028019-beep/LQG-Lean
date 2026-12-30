import LQG.Canonical.ChangingSpinWeyl
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Scalar resolvent / spectral-measure bridge. The Stieltjes recipe is
an explicit spectral-theorem input for a measure of the bare graph, not
an assumption of absolute continuity. Its uniform interval bound follows
from the graph-changing operator's independently proved geometric Green
profile. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Set Filter Topology
def spectralZ(c r:ℝ):ℂ:=(c:ℂ)+(r:ℂ)*Complex.I
def poisson(c r t:ℝ):ℝ:=r/((t-c)^2+r^2)
def Stieltjes(g:ℝ)(μ:Measure ℝ):Prop:=
  ∀c r:ℝ,0<r→∃u:H,(u,spectralZ c r •u+ket [])∈G g ∧
    (u []).im=∫t,poisson c r t ∂μ
theorem poisson_pos(c t:ℝ){r:ℝ}(hr:0<r):0<poisson c r t:=by unfold poisson;positivity
theorem poisson_top(c t:ℝ){r:ℝ}(hr:0<r):poisson c r t≤1/r:=by
  unfold poisson;apply (div_le_div_iff₀ (by positivity) hr).mpr;nlinarith only [sq_nonneg (t-c)]
theorem poisson_inside{t c r:ℝ}(hr:0<r)(h:t∈Icc (c-r) (c+r)):1/(2*r)≤poisson c r t:=by
  have lo:0≤t-c+r:=by linarith [h.1]
  have hi:0≤r-(t-c):=by linarith [h.2]
  unfold poisson
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg lo hi]
theorem poisson_integrable(μ:Measure ℝ)[IsFiniteMeasure μ](c:ℝ){r:ℝ}(hr:0<r):
    Integrable (poisson c r) μ:=by
  have cont:Continuous (poisson c r):=by
    have den:Continuous (fun t:ℝ=>(t-c)^2+r^2):=((continuous_id.sub continuous_const).pow 2).add continuous_const
    have nz(t:ℝ):(t-c)^2+r^2≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)).ne'
    exact (continuous_const (y:=r)).div den nz
  apply (integrable_const (1/r)).mono' cont.aestronglyMeasurable
  exact Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_pos (poisson_pos c t hr)];exact poisson_top c t hr
theorem interval_bound(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](her:Stieltjes g μ)(c:ℝ){r:ℝ}(hr:0<r):
    dn*μ.real (Icc (c-r) (c+r)) ≤ 2*r:=by
  obtain ⟨u,h,hm⟩:=her c r hr
  have im:(spectralZ c r).im≠0:=by simpa [spectralZ] using hr.ne'
  have m:=disk g im h
  have dn0:0≤dn:=by unfold dn;positivity
  have inte:Integrable (poisson c r) μ:=poisson_integrable μ c hr
  have q: μ.real (Icc (c-r) (c+r))*(1/(2*r)) ≤ ∫ t,poisson c r t ∂μ:=by
    calc
      _ = ∫ _ in Icc (c-r) (c+r),(1/(2*r)) ∂μ:=by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫t in Icc (c-r) (c+r),poisson c r t ∂μ:=setIntegral_mono_on
        (integrable_const _).integrableOn inte.integrableOn measurableSet_Icc (fun _ h'=>poisson_inside hr h')
      _ ≤ _:=setIntegral_le_integral inte (Eventually.of_forall fun t=>(poisson_pos c t hr).le)
  rw [one_div,←div_eq_mul_inv,←hm] at q
  have b:= (div_le_iff₀ (show 0<2*r by positivity)).mp q
  have v:dn*(u []).im<1:=(mul_le_mul_of_nonneg_left (Complex.im_le_norm _) dn0).trans_lt m
  nlinarith only [mul_le_mul_of_nonneg_left b dn0,mul_lt_mul_of_pos_right v (show 0<2*r by positivity)]
#print axioms poisson_integrable
#print axioms interval_bound
end
end LQG.Canonical.ChangingSpinTree
