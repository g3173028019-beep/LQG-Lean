import LQG.Geometry.GeneralCoherentError
import LQG.Geometry.CoherentPositiveMass
namespace LQG.Geometry.GeneralCoherentPositiveMass
noncomputable section
open Real Set MeasureTheory Matrix
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentEnvelope (base)
open LQG.Geometry.GeneralCoherentPhase (realConstant)
open LQG.Geometry.GeneralCoherentError (amplitude amp_nonneg amp_cont amp_lower realConstant_nonneg)
open LQG.Geometry.CoherentSaddleEnvelope (loss loss_nonneg)
open LQG.Geometry.CoherentSaddlePhase (coordinates_bound)
open LQG.Continuum.MatrixClass (su2HalfTr)
open LQG.Continuum.Sheet (probe hat probe_bounds probe_cont haar_box_lower)
namespace Old
abbrev window := LQG.Geometry.CoherentPositiveMass.window
end Old

def window (c:ℝ) (n:ℕ) := Old.window n/(c+1)

theorem window_pos {c:ℝ} (hc:0 ≤ c) {n:ℕ} (hn:0<n) : 0<window c n := div_pos (LQG.Geometry.CoherentPositiveMass.window_pos hn) (by linarith)

theorem window_le_one {c:ℝ} (hc:0 ≤ c) {n:ℕ} (hn:0<n) : window c n ≤ 1 := by
  unfold window
  apply (div_le_iff₀ (show 0<c+1 by linarith)).mpr
  linarith only [LQG.Geometry.CoherentPositiveMass.window_le_one hn,hc]

theorem window_square {c:ℝ} (hc:0 ≤ c) {n:ℕ} (hn:0<n) : (n:ℝ)*(window c n)^2=1/(16*(c+1)^2) := by
  unfold window
  rw [div_pow,←mul_div_assoc,LQG.Geometry.CoherentPositiveMass.window_square hn]
  have h : c+1≠0 := by linarith
  field_simp [h]

theorem near_loss {c:ℝ} (hc:0 ≤ c) {n:ℕ} (hn:0<n) (g:SU2) (h:Real.arccos (su2HalfTr g) ≤ window c n) :
  (n:ℝ)*c*loss g ≤ 1/16 := by
  let t:=Real.arccos (su2HalfTr g)
  have h0:0 ≤ t:=Real.arccos_nonneg _
  have ht:t ≤ window c n:=h
  have ha:= (coordinates_bound g).1
  have hcos:Real.cos t=su2HalfTr g:=Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  have hL:loss g=(Real.sin t)^2 := by unfold loss;rw [←hcos];linarith only [Real.sin_sq_add_cos_sq t]
  have hsin:0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [ht,window_le_one hc hn,Real.pi_gt_three])
  have h1:=pow_le_pow_left₀ hsin ((Real.sin_le h0).trans ht) 2
  have hh:(n:ℝ)*loss g ≤ 1/(16*(c+1)^2) := by rw [hL,←window_square hc hn];exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc
    _ = c*((n:ℝ)*loss g) := by ring
    _ ≤ c*(1/(16*(c+1)^2)) := mul_le_mul_of_nonneg_left hh hc
    _ = c/(16*(c+1)^2) := by ring
    _ ≤ 1/16 := by
      apply (div_le_iff₀ (show 0<16*(c+1)^2 by positivity)).mpr
      nlinarith only [hc,sq_nonneg c]

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem local_amp (u:ι→SU2) (he:Even (Fintype.card ι)) {n:ℕ} (hn:0<n) (g:SU2) (h:Real.arccos (su2HalfTr g) ≤ window (realConstant ι) n) : (1/2:ℝ) ≤ amplitude u g^n := by
  let C:=realConstant ι
  have hc:0 ≤ C:=realConstant_nonneg ι
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL:=near_loss hc hn g h
  have hnL:C*loss g ≤ 1/16 := by
    have hh:=mul_le_mul_of_nonneg_right hn' (mul_nonneg hc (loss_nonneg g))
    nlinarith only [hh,hL]
  have hb:0 ≤ 1-C*loss g := by linarith only [hnL]
  have hb' : -2 ≤ -C*loss g := by linarith only [hnL]
  have hB:=one_add_mul_le_pow hb' n
  have hB':1+(n:ℝ)*(-C*loss g) ≤ (1-C*loss g)^n := by simpa only [neg_mul,←sub_eq_add_neg] using hB
  calc
    _ ≤ 1+(n:ℝ)*(-C*loss g) := by nlinarith only [hL]
    _ ≤ _ := hB'
    _ ≤ _ := pow_le_pow_left₀ hb (amp_lower u he g) n

theorem probe_comparison (u:ι→SU2) (he:Even (Fintype.card ι)) {n:ℕ} (hn:0<n) (g:SU2) : (1/2:ℝ)*probe (window (realConstant ι) n) g ≤ amplitude u g^n := by
  let C:=realConstant ι
  have hc:0 ≤ C:=realConstant_nonneg ι
  by_cases h:Real.arccos (su2HalfTr g) ≤ window C n
  · calc
      _ ≤ (1/2:ℝ)*1 := mul_le_mul_of_nonneg_left (probe_bounds (window_pos hc hn) g).2 (by norm_num)
      _ = 1/2 := by ring
      _ ≤ _ := local_amp u he hn g h
  · have h1 : 1 ≤ Real.arccos (su2HalfTr g)/window C n := (le_div_iff₀ (window_pos hc hn)).2 (by simpa using le_of_lt (lt_of_not_ge h))
    change (1/2:ℝ)*probe (window C n) g ≤ _
    unfold probe hat
    rw [max_eq_left (by linarith only [h1] : 1-Real.arccos (su2HalfTr g)/window C n ≤ 0),mul_zero]
    exact pow_nonneg (amp_nonneg u g) _

def lowerConstant (ι:Type) [Fintype ι] : ℝ := 1/(768*Real.pi^3*(realConstant ι+1)^3)

theorem lowerConstant_pos (ι:Type) [Fintype ι] : 0<lowerConstant ι := by
  have h:=realConstant_nonneg ι
  unfold lowerConstant;positivity

theorem positive_mass (u:ι→SU2) (he:Even (Fintype.card ι)) {n:ℕ} (hn:0<n) : lowerConstant ι ≤ (Real.sqrt (n:ℝ))^3*(∫g:SU2,amplitude u g^n ∂H) := by
  let C:=realConstant ι
  have hc:0 ≤ C:=realConstant_nonneg ι
  have hC:C+1≠0 := by linarith
  have hs:0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hi : Integrable (fun g:SU2=>amplitude u g^n) H := ((amp_cont u).pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (probe (window C n)) H := (probe_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : (1/2:ℝ)*(∫g:SU2,probe (window C n) g ∂H) ≤ ∫g:SU2,amplitude u g^n ∂H := by
    rw [←integral_const_mul]
    exact integral_mono (hp.const_mul _) hi (probe_comparison u he hn)
  have hw := haar_box_lower (window_pos hc hn) (window_le_one hc hn)
  calc
    _ = (Real.sqrt (n:ℝ))^3*((1/2)*(window C n)^3/(6*Real.pi^3)) := by
      change 1/(768*Real.pi^3*(C+1)^3)=_
      unfold window Old.window LQG.Geometry.CoherentPositiveMass.window
      field_simp [hs.ne',Real.pi_ne_zero,hC]
      <;> ring
    _ = (Real.sqrt (n:ℝ))^3*((1/2)*((window C n)^3/(6*Real.pi^3))) := by ring
    _ ≤ (Real.sqrt (n:ℝ))^3*((1/2)*(∫g:SU2,probe (window C n) g ∂H)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (by positivity)
#print axioms near_loss
#print axioms local_amp
#print axioms positive_mass
end
end LQG.Geometry.GeneralCoherentPositiveMass
