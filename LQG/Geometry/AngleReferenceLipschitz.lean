import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace LQG.Geometry.AngleReferenceLipschitz
noncomputable section
open Real

def margin (y:ℝ) := min (arccos y) (Real.pi-arccos y)/2

def lip (y:ℝ) := Real.pi^2/(4*margin y)

theorem margin_pos {y:ℝ} (hy₁:-1<y) (hy₂:y<1) : 0<margin y := by
  unfold margin
  exact div_pos (lt_min (Real.arccos_pos.mpr hy₂) (sub_pos.mpr (Real.arccos_lt_pi.mpr hy₁))) (by norm_num)

theorem lip_nonneg {y:ℝ} (hy₁:-1<y) (hy₂:y<1) : 0≤ lip y := by unfold lip;positivity [margin_pos hy₁ hy₂]

theorem sin_mid_lower {b t ψ:ℝ} (hb:0≤ b) (ht:0≤ t) (ht':t≤ Real.pi) (hψ:0≤ψ) (hψ':ψ≤ Real.pi)
    (hbψ: b≤ψ/2) (hbπ: b≤(Real.pi-ψ)/2) : 2/Real.pi*b≤ Real.sin ((t+ψ)/2) := by
  let u:=(t+ψ)/2
  have h0 : b≤ u := by unfold u;linarith only [hbψ,ht]
  have h1 : b≤ Real.pi-u := by unfold u;linarith only [hbπ,ht']
  have hb' : b≤ Real.pi/2 := by linarith only [h0,h1]
  apply (Real.mul_le_sin hb hb').trans
  by_cases h:u≤ Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h0
  · have hp : Real.pi-u≤ Real.pi/2 := by linarith only [h]
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤ b by linarith [Real.pi_pos,hb]) hp h1
    simpa only [Real.sin_pi_sub] using hsin

theorem arccos_reference {x y:ℝ} (hx₁:-1≤ x) (hx₂:x≤1) (hy₁:-1<y) (hy₂:y<1) :
    |arccos x-arccos y|≤ lip y*|x-y| := by
  let t:=arccos x
  let ψ:=arccos y
  let b:=margin y
  let d:=|(t-ψ)/2|
  have ht:0≤ t := Real.arccos_nonneg _
  have ht':t≤ Real.pi := Real.arccos_le_pi _
  have hψ:0≤ψ := Real.arccos_nonneg _
  have hψ':ψ≤ Real.pi := Real.arccos_le_pi _
  have hb:0<b := margin_pos hy₁ hy₂
  have hbψ:b≤ψ/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hbπ:b≤(Real.pi-ψ)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hmid : 2/Real.pi*b≤ Real.sin ((t+ψ)/2) := sin_mid_lower hb.le ht ht' hψ hψ' hbψ hbπ
  have hd : 0≤ d := abs_nonneg _
  have hd' : d≤ Real.pi/2 := by unfold d;apply abs_le.mpr;constructor <;> linarith only [ht,ht',hψ,hψ']
  have hsd := Real.mul_le_sin hd hd'
  have hm0 : 0≤2/Real.pi*b := by positivity
  have hd0 : 0≤2/Real.pi*d := by positivity
  have hs0 : 0≤ Real.sin ((t+ψ)/2) := hm0.trans hmid
  have he : |x-y|=2*Real.sin ((t+ψ)/2)*Real.sin d := by
    have hx : Real.cos t=x := Real.cos_arccos hx₁ hx₂
    have hy : Real.cos ψ=y := Real.cos_arccos hy₁.le hy₂.le
    rw [←hx,←hy,Real.cos_sub_cos,abs_mul,abs_mul,abs_of_nonneg hs0,Real.abs_sin_eq_sin_abs_of_abs_le_pi (show |(t-ψ)/2|≤ Real.pi from hd'.trans (by linarith [Real.pi_pos]))]
    change (2:ℝ)*Real.sin ((t+ψ)/2)*Real.sin d = _
    rfl
  have hprod : (2/Real.pi*b)*(2/Real.pi*d)≤ Real.sin ((t+ψ)/2)*Real.sin d := mul_le_mul hmid hsd hd0 hs0
  have hlow : 2*((2/Real.pi*b)*(2/Real.pi*d))≤|x-y| := by
    rw [he,mul_assoc 2 (Real.sin ((t+ψ)/2)) (Real.sin d)]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤2)
  have hd_eq : d=|t-ψ|/2 := by unfold d;rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  rw [hd_eq] at hlow
  unfold lip
  change |t-ψ|≤(Real.pi^2/(4*b))*|x-y|
  have hpi := Real.pi_pos
  have hl : (4*b)*|t-ψ|≤ Real.pi^2*|x-y| := by
    have hh:=mul_le_mul_of_nonneg_left hlow (sq_nonneg Real.pi)
    have hc : Real.pi^2*(2*((2/Real.pi*b)*(2/Real.pi*(|t-ψ|/2))))=4*b*|t-ψ| := by field_simp [Real.pi_ne_zero];ring
    rwa [hc] at hh
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos (by norm_num) hb)).mpr (by simpa only [mul_comm (|t-ψ|)] using hl)

theorem arccos_reference_sq {x y:ℝ} (hx₁:-1≤ x) (hx₂:x≤1) (hy₁:-1<y) (hy₂:y<1) :
    (arccos x-arccos y)^2≤(lip y*(x-y))^2 := by
  have h:=pow_le_pow_left₀ (abs_nonneg _) (arccos_reference hx₁ hx₂ hy₁ hy₂) 2
  simpa only [sq_abs,mul_pow] using h

#print axioms arccos_reference
#print axioms arccos_reference_sq
end
end LQG.Geometry.AngleReferenceLipschitz
