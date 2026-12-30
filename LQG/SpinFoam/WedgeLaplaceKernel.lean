import LQG.SpinFoam.PortLowestBeta
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A complex endpoint Laplace estimate specialized to the native EPRL
Cartan wedge, with the half-line tail kept, not excised. Here `a=exp(-2r)`.
The large-spin parameter is n=2j; γ remains arbitrary real. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def phase (a γ t:ℝ):ℂ:=↑(-(Real.log (1+t)+Real.log (1+a*t))/2)+
  ↑(γ*(Real.log (1+a*t)-Real.log (1+t))/2)*I
def amp (a t:ℝ):ℝ:=((1+t)*(1+a*t))⁻¹
def reduced (a γ:ℝ) (n:ℕ) (t:ℝ):ℂ:=Complex.exp ((n:ℂ)*phase a γ t)*(amp a t:ℂ)
def slope (a γ:ℝ):ℂ := ↑(-(1+a)/2)+↑(γ*(a-1)/2)*I

theorem scaled_log (b:ℝ) {y:ℝ} (hy:0<y) : Tendsto
    (fun n:ℕ=>(n:ℝ)*Real.log (1+b*(y/n))) atTop (𝓝 (b*y)) := by
  have hd:HasDerivAt (fun t:ℝ=>Real.log (1+b*t)) b 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add 1).log (by norm_num) using 1 <;> simp
  have ht : Tendsto (fun n:ℕ=>y/(n:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_pos hy (Nat.cast_pos.mpr hn)
  have H:=(hd.tendsto_slope_zero_right.comp ht).mul_const y
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,zero_add,mul_zero,add_zero,Real.log_one,sub_zero,smul_eq_mul,inv_div]
  field_simp [hy.ne']

theorem reduced_limit (a γ:ℝ) {y:ℝ} (hy:0<y) :
    Tendsto (fun n:ℕ=>reduced a γ n (y/n)) atTop (𝓝 (Complex.exp (slope a γ*y))) := by
  have h1:Tendsto (fun n:ℕ=>(n:ℝ)*Real.log (1+y/n)) atTop (𝓝 y):=by simpa using scaled_log 1 hy
  have ha:=scaled_log a hy
  have sumR := ((h1.add ha).neg.div_const 2)
  have difR := (((ha.sub h1).const_mul γ).div_const 2)
  have sumC:=Complex.continuous_ofReal.continuousAt.tendsto.comp sumR
  have difC:=Complex.continuous_ofReal.continuousAt.tendsto.comp difR
  have hp : Tendsto (fun n:ℕ=>(n:ℂ)*phase a γ (y/n)) atTop (𝓝 (slope a γ*y)) := by
    convert sumC.add (difC.mul_const I) using 1
    · funext n;simp [phase];ring
    · simp [slope];ring
  have ht:Tendsto (fun n:ℕ=>y/(n:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hw:ContinuousAt (amp a) 0 := by unfold amp;fun_prop (disch:=norm_num)
  have H:=(Complex.continuous_exp.continuousAt.tendsto.comp hp).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.tendsto.comp ht))
  simpa [reduced,amp] using H

def tailMajor (y:ℝ):ℝ:=16/(1+y)^2

theorem major_integrable : IntegrableOn tailMajor (Ioi 0) := by
  have H:=(LightlikePort.radial_integral 0).1.const_mul 16
  change Integrable (fun y:ℝ=>16/(1+y)^2) (volume.restrict (Ioi 0))
  simpa [div_eq_mul_inv] using H

theorem reduced_major {a:ℝ} (ha:0<a) (γ:ℝ) {n:ℕ} (hn:4≤n) {y:ℝ} (hy:0<y) :
    ‖reduced a γ n (y/n)‖ ≤ tailMajor y := by
  let N:ℝ:=n
  let t:=y/N
  have hN:4≤N:=by dsimp [N];exact_mod_cast hn
  have Npos:0<N:=by linarith
  have ht:0≤t:=div_nonneg hy.le Npos.le
  have hp:0<1+t:=by linarith
  have hq:0<1+a*t:=by positivity
  have hl:0≤Real.log (1+a*t):=Real.log_nonneg (by nlinarith [mul_nonneg ha.le ht])
  have hb:=one_add_mul_self_le_rpow_one_add (by linarith : -1≤t) (show 1≤N/4 by linarith)
  have hsmall : 1+y/4≤Real.exp (Real.log (1+t)*(N/4)) := by
    rw [←Real.rpow_def_of_pos hp];convert hb using 1;dsimp [t];field_simp
  have hsquare : (1+y/4)^2≤Real.exp (N*Real.log (1+t)/2) := by
    rw [show N*Real.log (1+t)/2=Real.log (1+t)*(N/4)+Real.log (1+t)*(N/4) by ring,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) hsmall 2
  have en : Real.exp (N * (-(Real.log (1+t)+Real.log (1+a*t))/2)) ≤ ((1+y/4)^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(N*Real.log (1+t)/2)) := by apply Real.exp_le_exp.mpr;nlinarith [mul_nonneg Npos.le hl]
      _ = _ := Real.exp_neg _
      _ ≤ _ := inv_anti₀ (by positivity) hsquare
  have hw : |amp a t| ≤ 1 := by
    rw [amp,abs_of_pos (inv_pos.mpr (mul_pos hp hq)),inv_le_one₀ (mul_pos hp hq)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith [mul_nonneg ha.le ht])
  calc
    _ = Real.exp (N*(-(Real.log (1+t)+Real.log (1+a*t))/2))*|amp a t| := by
      simp [reduced,phase,N,t,norm_mul,Complex.norm_exp,Complex.mul_re]
    _ ≤ ((1+y/4)^2)⁻¹:= (mul_le_of_le_one_right (Real.exp_pos _).le hw).trans en
    _ ≤ tailMajor y := by
      unfold tailMajor;rw [←one_div];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr;nlinarith

#print axioms scaled_log
#print axioms reduced_limit
#print axioms reduced_major
end
end LQG.SpinFoam.Laplace
