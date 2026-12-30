import LQG.Continuum.AngularCore
import LQG.Continuum.PhysicalCenterBalance
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
/-! Actual angle-resolved, critical-window one-plaquette asymptotics.
The neighborhood scale is the physical SU(2) angle θ=β/√m (x=cos(θ/2)).
Both centers are resolved, with controlled contributions of all higher spins. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.Angular
open HanFace CenterResidue

def rad (β:ℝ) (m:ℕ) := β/(2*sqrt (m:ℝ))
def height (l:ℝ) (m:ℕ) (x:ℝ) := (face l (3*m+1)).eval x/(face l (3*m+1)).eval 1
def demodSign (b:Bool) (m:ℕ) : ℝ := if b then (-1)^m else 1
def centerLimit (b:Bool) (t:ℝ) := if b then eta t else 1

theorem radial_square (β:ℝ) (m:ℕ) : (rad β m)^2=β^2/(4*(m:ℝ)) := by
  simp [rad,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg m)]
  <;> ring

theorem radial_cos_tendsto (β:ℝ) :
    Tendsto (fun m:ℕ=>cos (rad β m)^m) atTop (𝓝 (exp (-β^2/8))) := by
  let f := fun m:ℕ=>(m:ℝ)*(cos (rad β m)-1)
  have h (m:ℕ) (hm:1≤m) : 0≤f m-(-β^2/8) ∧ f m-(-β^2/8)≤β^4/384*(1/(m:ℝ)) := by
    have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    have h2 : (m:ℝ)*(rad β m)^2=β^2/4 := by rw [radial_square];field_simp
    have h4 : (m:ℝ)*(rad β m)^4=β^4/(16*(m:ℝ)) := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,radial_square]
      field_simp;ring
    have hl:=mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=rad β m)) hm0.le
    have hu:=mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_div_two_add_pow_four (rad β m)) hm0.le
    have he : β^4/(16*(m:ℝ))=β^4/16*(1/(m:ℝ)) := by ring
    rw [he] at h4
    dsimp [f];constructor <;> linarith only [hl,hu,h2,h4]
  have hy := tendsto_one_div_atTop_nhds_zero_nat.const_mul (β^4/384)
  have h':Tendsto (fun m=>f m-(-β^2/8)) atTop (𝓝 0) := squeeze_zero'
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(h m hm).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(h m hm).2) (by simpa using hy)
  have h'' : Tendsto f atTop (𝓝 (-β^2/8)) := tendsto_sub_nhds_zero_iff.mp h'
  have hc := Real.tendsto_one_add_pow_exp_of_tendsto (g:=fun m:ℕ=>cos (rad β m)-1) h''
  simpa using hc

theorem center_height_limit {t:ℝ} (ht:t∈band) (b:Bool) :
    Tendsto (fun m:ℕ=>demodSign b m*height (t^3/4) m (orient b 1)) atTop (𝓝 (centerLimit b t)) := by
  cases b
  · apply tendsto_const_nhds.congr' ((eventually_ge_atTop (1:ℕ)).mono ?_)
    intro m hm;simp [demodSign,height,orient,centerLimit,(positive_partition (band_switch ht).1 (A:=3*m+1) (by omega)).ne']
  · have h := physical_center_limit ht
    unfold demod at h
    simpa [demodSign,centerLimit,orient,height,mul_div_assoc] using h

theorem local_gaussian {t:ℝ} (ht:t∈band) (b:Bool) (β:ℝ) :
    Tendsto (fun m:ℕ=>demodSign b m*height (t^3/4) m (orient b (cos (rad β m)))) atTop
      (𝓝 (exp (-β^2/8)*centerLimit b t)) := by
  let l := t^3/4
  let f := fun m:ℕ=>demodSign b m*height l m (orient b (cos (rad β m)))
  let g := fun m:ℕ=>cos (rad β m)^m*(demodSign b m*height l m (orient b 1))
  have ha (m:ℕ) : |demodSign b m|=1 := by cases b <;> simp [demodSign,abs_pow]
  have he (m:ℕ) (hm:1≤m) : |f m-g m| ≤ (β^2*widthBound l/4)*(1/(m:ℝ)) := by
    have h:=face_core hm (band_switch ht).1 (band_switch ht).2 b (rad β m)
    change |height l m _-cos (rad β m)^m*height l m _|≤_ at h
    change |demodSign b m*height l m _-cos (rad β m)^m*(demodSign b m*height l m _)|≤_
    rw [mul_left_comm (cos (rad β m)^m) (demodSign b m),←mul_sub,abs_mul,ha,one_mul]
    apply h.trans_eq; rw [radial_square];ring
  have h0 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (β^2*widthBound l/4)
  have hd := squeeze_zero' (Eventually.of_forall (fun m=>abs_nonneg (f m-g m)))
    ((eventually_ge_atTop (1:ℕ)).mono he) (by simpa using h0)
  have hdiff : Tendsto (fun m=>f m-g m) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hd)
  have hg:Tendsto g atTop (𝓝 (exp (-β^2/8)*centerLimit b t)) := (radial_cos_tendsto β).mul (center_height_limit ht b)
  simpa using hdiff.add hg

theorem balanced_shrinking_neighborhood :
    ∃ l:ℝ,(5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
      ∀ β:ℝ,Tendsto (fun m:ℕ=>height l m (cos (rad β m))) atTop (𝓝 (exp (-β^2/8))) ∧
          Tendsto (fun m:ℕ=>height l m (-cos (rad β m))) atTop (𝓝 0) := by
  obtain ⟨t,ht,h0,hl,hu⟩ := balanced_exists
  refine ⟨t^3/4,hl,hu,?_⟩
  intro β;constructor
  · simpa [demodSign,centerLimit,orient] using local_gaussian ht false β
  · have h := (local_gaussian ht true β).abs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [centerLimit,demodSign,orient,h0,abs_mul,abs_pow,Real.norm_eq_abs] using h
#print axioms radial_cos_tendsto
#print axioms local_gaussian
#print axioms balanced_shrinking_neighborhood
end LQG.Continuum.Angular
