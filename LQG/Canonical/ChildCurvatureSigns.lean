import LQG.Canonical.ChildArrowhead
/-! Positive integer uniform incidence in the six-valent child.
The individual channels cross zero at different points: m=2 is
already negative from c=6, while the four-valent parent stays positive
through c=8. No fitted decimal sign tests are used. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open LQG.Canonical.WedgeDynamics (antisym symmVal opening opening_bounds)
def aa(k:Fin 3):ℝ:=12-2*k.val
def bb(k:Fin 3):ℝ:=14+2*k.val
def realLevel (c:ℝ) (k:Fin 3):ℝ:=aa k*antisym c+bb k*symmVal c
def cut:Fin 3→ℕ:=![8,6,5]
theorem level_real (c:ℝ) (k:Fin 3):SixChild.level c k.val=(realLevel c k:ℝ):=by
  unfold SixChild.level realLevel aa bb;push_cast;rfl
theorem narrow:opening<1.917:=by
  let b:ℝ:=341/1000
  have hs:1/3<Real.sin b:=lt_trans (by norm_num [b]) (Real.sin_gt_sub_cube (by norm_num [b]))
  have ha:=Real.arcsin_lt_arcsin (by norm_num:(-1:ℝ)≤1/3) hs (Real.sin_le_one _)
  rw [Real.arcsin_sin (by dsimp [b];linarith [Real.pi_pos]) (by dsimp [b];linarith [Real.pi_gt_d2])] at ha
  dsimp [b] at ha
  rw [opening,Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.pi_lt_d2]
theorem band_crossings (k:Fin 3):
    (cut k:ℝ)*bb k*opening<2*Real.pi*(aa k*Real.sqrt 3+bb k) ∧
    2*Real.pi*(aa k*Real.sqrt 3+bb k)<(cut k+1:ℝ)*bb k*opening:=by
  have hp:=Real.pi_pos;have hs:=Real.sqrt_nonneg 3
  have h2:Real.sqrt 3^2=3:=Real.sq_sqrt (by norm_num)
  have hsl:(1.732:ℝ)<Real.sqrt 3:=by nlinarith only [hs,h2]
  have hsu:Real.sqrt 3<(1.733:ℝ):=by nlinarith only [hs,h2]
  have hpl:=mul_lt_mul_of_pos_left hsl hp
  have hpu:=mul_lt_mul_of_pos_left hsu hp
  have hl:=opening_bounds.1;have hu:=narrow;have L:=Real.pi_gt_d2;have U:=Real.pi_lt_d2
  fin_cases k <;>norm_num [cut,aa,bb] <;>constructor <;>
    nlinarith only [hl,hu,L,U,hpl,hpu]
theorem scaled_level (c:ℝ) (hc:c≠0) (k:Fin 3):
    (2*c)*realLevel c k=2*Real.pi*(aa k*Real.sqrt 3+bb k)-c*bb k*opening:=by
  unfold realLevel antisym symmVal opening;field_simp [hc];ring
theorem level_sign (c:ℕ) (hc:0<c) (k:Fin 3):
    (0<realLevel c k↔c≤cut k) ∧ (realLevel c k<0↔cut k<c):=by
  have hpos:0<(c:ℝ):=by exact_mod_cast hc
  have hbo:0<bb k*opening:=by
    have h1:0<bb k:=by unfold bb;positivity
    have ht:=opening_bounds.1
    exact mul_pos h1 (by linarith [Real.pi_pos])
  have h:=scaled_level c hpos.ne' k
  have t:=band_crossings k
  by_cases a:c≤cut k
  · have hr:(c:ℝ)≤cut k:=by exact_mod_cast a
    have hp:0<realLevel c k:=by
      apply pos_of_mul_pos_right (a:=2*(c:ℝ)) _ (by positivity)
      rw [h];nlinarith only [t.1,mul_nonneg (sub_nonneg.mpr hr) hbo.le]
    exact ⟨iff_of_true hp a,iff_of_false hp.not_gt (by omega)⟩
  · have hr:(cut k:ℝ)+1≤c:=by exact_mod_cast (show cut k+1≤c by omega)
    have hn:realLevel c k<0:=by
      apply neg_of_mul_neg_right (a:=2*(c:ℝ)) _ (by positivity)
      rw [h];nlinarith only [t.2,mul_nonneg (sub_nonneg.mpr hr) hbo.le]
    exact ⟨iff_of_false hn.not_gt a,iff_of_true hn (by omega)⟩
#print axioms band_crossings
#print axioms scaled_level
#print axioms level_sign
end
end LQG.Canonical.ChildOpen
