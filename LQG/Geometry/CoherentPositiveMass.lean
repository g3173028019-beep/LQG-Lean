import LQG.Geometry.CoherentSaddleError
import LQG.Continuum.SmallHaar

namespace LQG.Geometry.CoherentPositiveMass
noncomputable section
open Real Set MeasureTheory
open scoped Topology
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase LQG.Geometry.CoherentSaddleError
open LQG.Continuum.MatrixClass (su2HalfTr)
open LQG.Continuum.Sheet (hat probe probe_bounds probe_cont haar_box_lower)

def window (n:ℕ) : ℝ := 1/(4*Real.sqrt (n:ℝ))

theorem amplitude_cont : Continuous amplitude := by
  unfold amplitude base
  exact continuous_const.max (Complex.continuous_re.comp (kernel_cont _ _))

theorem window_pos {n:ℕ} (hn:0<n) : 0<window n := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold window;positivity

theorem window_le_one {n:ℕ} (hn:0<n) : window n≤1 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hs : 1≤Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt h1
  unfold window
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hs]

theorem window_square {n:ℕ} (hn:0<n) : (n:ℝ)*(window n)^2=1/16 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold window
  rw [div_pow,mul_pow,Real.sq_sqrt hnR.le]
  field_simp
  <;> ring

theorem near_loss {n:ℕ} (hn:0<n) (g:SU2) (h:Real.arccos (su2HalfTr g)≤window n) :
    (n:ℝ)*loss g≤1/16 := by
  let t:=Real.arccos (su2HalfTr g)
  have h0 : 0≤t := Real.arccos_nonneg _
  have ht : t≤window n := h
  have ha: |su2HalfTr g|≤1 := (coordinates_bound g).1
  have hc : Real.cos t=su2HalfTr g := Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  have hl : loss g=(Real.sin t)^2 := by unfold loss;rw [←hc];linarith only [Real.sin_sq_add_cos_sq t]
  have hsn : 0≤Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [ht,window_le_one hn,Real.pi_gt_three])
  have h1 := pow_le_pow_left₀ hsn ((Real.sin_le h0).trans ht) 2
  rw [hl,←window_square hn]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem local_amp {n:ℕ} (hn:0<n) (g:SU2) (h:Real.arccos (su2HalfTr g)≤window n) : (1/2:ℝ)≤amplitude g^n := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hnL := near_loss hn g h
  have hL : loss g≤1/16 := by
    have h := mul_le_mul_of_nonneg_right h1 (loss_nonneg g)
    linarith only [hnL,h]
  have hb : 0≤1-3*loss g := by linarith only [hL]
  have hb' : -2≤ -3*loss g := by linarith only [hL]
  have b := one_add_mul_le_pow hb' n
  calc
    _ ≤ 1+(n:ℝ)*(-3*loss g) := by nlinarith only [hnL]
    _ ≤ (1-3*loss g)^n := by simpa only [sub_eq_add_neg,neg_mul,one_mul] using b
    _ ≤ _ := pow_le_pow_left₀ hb (amplitude_lower g) n

theorem probe_comparison {n:ℕ} (hn:0<n) (g:SU2) : (1/2:ℝ)*probe (window n) g≤amplitude g^n := by
  by_cases h:Real.arccos (su2HalfTr g)≤window n
  · calc
      _ ≤ (1/2:ℝ)*1 := mul_le_mul_of_nonneg_left (probe_bounds (window_pos hn) g).2 (by norm_num)
      _ = 1/2 := by ring
      _ ≤ _ := local_amp hn g h
  · have h1 : 1≤Real.arccos (su2HalfTr g)/window n := (le_div_iff₀ (window_pos hn)).2 (by simpa using le_of_lt (lt_of_not_ge h))
    unfold probe hat
    rw [max_eq_left (by linarith only [h1] : 1-Real.arccos (su2HalfTr g)/window n≤0),mul_zero]
    exact pow_nonneg (amplitude_nonneg g) _

theorem positive_mass {n:ℕ} (hn:0<n) :
    1/(768*Real.pi^3)≤(Real.sqrt (n:ℝ))^3*(∫g:SU2,amplitude g^n ∂H) := by
  have hs:0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hi : Integrable (fun g:SU2=>amplitude g^n) H := (amplitude_cont.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (probe (window n)) H := (probe_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : (1/2:ℝ)*(∫g:SU2,probe (window n) g ∂H)≤∫g:SU2,amplitude g^n ∂H := by
    rw [←integral_const_mul]
    exact integral_mono (hp.const_mul _) hi (probe_comparison hn)
  have hw := haar_box_lower (window_pos hn) (window_le_one hn)
  calc
    _ = (Real.sqrt (n:ℝ))^3*((1/2)*(window n)^3/(6*Real.pi^3)) := by unfold window;field_simp [hs.ne',Real.pi_ne_zero];ring
    _ = (Real.sqrt (n:ℝ))^3*((1/2)*((window n)^3/(6*Real.pi^3))) := by ring
    _ ≤ (Real.sqrt (n:ℝ))^3*((1/2)*(∫g:SU2,probe (window n) g ∂H)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

#print axioms local_amp
#print axioms positive_mass
end
end LQG.Geometry.CoherentPositiveMass
