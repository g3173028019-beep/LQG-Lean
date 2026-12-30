import LQG.SpinFoam.ZeroSpinGauge
import LQG.SpinFoam.CoherentNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A precise test of the *booster* cutoff, different from the face-spin
sum. Even the (k,ρ)=(0,0) principal series moves its spin-0 coherent vector
out of its lowest line under an actual noncompact Cartan boost. The exact
orthogonal leakage fraction is 1−(r/sinh r)². -/
namespace LQG.SpinFoam.Boost
open Complex Matrix MeasureTheory LightlikePort Filter
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

def eta:Spinor:=(1,0)
theorem eta_unit : sizeSq eta=1 := by simp [eta,sizeSq]
def seed:L2C:=coherentVector 0 0 (antipode eta) ((sizeSq_antipode _).trans eta_unit)
def moved (r:ℝ):L2C:=principalSeries 0 0 (mirrorFrame (cartanFrame r)) seed
def sincH (r:ℝ):ℝ:=if r=0 then 1 else r/Real.sinh r

theorem seed_norm : ‖seed‖^2=Real.pi := by
  simpa only [seed,Nat.cast_zero,zero_add,div_one] using (coherentVector_normalization 0 0 (antipode eta) ((sizeSq_antipode _).trans eta_unit))
theorem moved_norm (r:ℝ) : ‖moved r‖=‖seed‖:=principalSeries_norm ..

theorem overlap (r:ℝ) : ⟪seed,moved r⟫_ℂ=↑(Real.pi*sincH r) := by
  have he := coherent_face_as_inner 0 0 1 (cartanFrame r) (antipode eta) eta ((sizeSq_antipode _).trans eta_unit) eta_unit
  simp only [Nat.cast_zero,zero_div,zero_mul,Int.ofNat_zero,mirrorFrame_one,principalSeries_one,one_apply_eq_self] at he
  change _=⟪seed,moved r⟫_ℂ at he
  rw [←he]
  simp only [zero_spin_density,integral_complex_ofReal]
  congr 1
  have h (u:ℂ) : pairMass 1 (cartanFrame r) u=bareChartMass r u := by
    simp only [pairMass,bareChartMass,frame_length_form]
  simp_rw [h]
  by_cases hr:r=0
  · subst r;simp [sincH,cartan_mass_zero]
  · rw [cartan_mass_nonzero hr,sincH,if_neg hr]

def omitted (r:ℝ) := moved r-(sincH r:ℂ) • seed

theorem line_orthogonal (r:ℝ) : ⟪seed,omitted r⟫_ℂ=0 := by
  rw [omitted,inner_sub_right,inner_smul_right,overlap,inner_self_eq_norm_sq_to_K]
  change ((Real.pi*sincH r:ℝ):ℂ)-(sincH r:ℂ)*(‖seed‖:ℂ)^2=0
  rw [←ofReal_pow,seed_norm];push_cast;ring

theorem leakage (r:ℝ) : ‖omitted r‖^2=Real.pi*(1-(sincH r)^2) := by
  have hin : ⟪moved r,seed⟫_ℂ=(↑(Real.pi*sincH r):ℂ) := by
    rw [←inner_conj_symm,overlap,Complex.conj_ofReal]
  rw [omitted,@norm_sub_sq ℂ,inner_smul_right,hin,norm_smul,mul_pow,moved_norm,seed_norm,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,←Complex.ofReal_mul];change Real.pi-2*(sincH r*(Real.pi*sincH r))+sincH r^2*Real.pi=_;ring

theorem leakage_positive {r:ℝ} (hr:0<r) : 0<‖omitted r‖^2 := by
  rw [leakage,sincH,if_neg hr.ne']
  have hs:=Real.sinh_pos_iff.mpr hr
  have hlt : r/Real.sinh r<1 := (div_lt_one hs).mpr (Real.self_lt_sinh_iff.mpr hr)
  exact mul_pos Real.pi_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_pos (div_pos hr hs)];exact hlt)))

theorem sincH_decay : Tendsto sincH atTop (𝓝 0) := by
  have hz : Tendsto (fun r:ℝ=>r*Real.exp (-r)) atTop (𝓝 0) := by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have he : Tendsto (fun r:ℝ=>Real.exp (-r)) atTop (𝓝 0):= Real.tendsto_exp_neg_atTop_nhds_zero
  have F : Tendsto (fun r:ℝ=>(2*(r*Real.exp (-r)))/(1-(Real.exp (-r))^2)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hz).div (tendsto_const_nhds.sub (he.pow 2)) (by norm_num : (1:ℝ)-0^2≠0)
  apply F.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [sincH,if_neg hr.ne',Real.sinh_eq,Real.exp_neg]
  have hp:=Real.exp_pos r
  field_simp
  <;> ring

theorem full_leakage_limit : Tendsto (fun r:ℝ=>‖omitted r‖^2) atTop (𝓝 Real.pi) := by
  simp_rw [leakage];simpa using (tendsto_const_nhds (x:=Real.pi)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (sincH_decay.pow 2))

#print axioms overlap
#print axioms leakage
#print axioms full_leakage_limit
end
end LQG.SpinFoam.Boost
