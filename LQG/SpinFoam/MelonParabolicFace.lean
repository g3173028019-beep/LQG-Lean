import LQG.SpinFoam.MelonRegularFaceLoss

/-! The two degenerate closed transport strata excluded from the
regular eigenline estimate. At a noncentral parabolic SL₂ transport
there is a genuine Jordan contribution: after matching one endpoint,
the other determinant has a quadratic transverse term κ v². Thus the
lost regular quadratic direction becomes quartically attenuated, not
flat. At central transport (κ=0) an entire common projective direction
remains flat. The theorem is local with fixed Lorentz frames. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

theorem jordan_back_determinant (X Y U V : Frame) (z0 z1 : Spinor)
    (r κ : ℂ)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=spinAdd (scale κ z0) (scale r z1))
    (u v : ℂ) :
    areaDet (transport V (matchedEigenChart X U z0 z1 v))
      (transport Y (affineEigenChart z0 z1 u)) =
      areaDet z0 z1*(r*(u-v)+κ*u*v) := by
  rw [pulled_chart_back,transport_determinant]
  unfold affineEigenChart
  rw [transport_spin_add,transport_scale,h0,h1]
  unfold areaDet spinAdd scale
  ring

theorem jordan_eigenvalue_squared (X Y U V : Frame) (z0 z1 : Spinor)
    (r κ : ℂ) (h : areaDet z0 z1≠0)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=spinAdd (scale κ z0) (scale r z1)) :
    r^2=1 := by
  have H:=transport_determinant (X*U⁻¹*V*Y⁻¹) z0 z1
  rw [h0,h1] at H
  have E : areaDet (scale r z0) (spinAdd (scale κ z0) (scale r z1)) =
      r^2*areaDet z0 z1 := by unfold areaDet spinAdd scale;ring
  rw [E] at H
  have H' : r^2*areaDet z0 z1=1*areaDet z0 z1 := by simpa only [one_mul] using H
  exact mul_right_cancel₀ h H'

theorem jordan_parabolic_sign (X Y U V : Frame) (z0 z1 : Spinor)
    (r κ : ℂ) (h : areaDet z0 z1≠0)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=spinAdd (scale κ z0) (scale r z1)) :
    r=1 ∨ r= -1 := by
  have R:=jordan_eigenvalue_squared X Y U V z0 z1 r κ h h0 h1
  have E : (r-1)*(r+1)=0 := by linear_combination R
  rcases mul_eq_zero.mp E with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · exact Or.inr (eq_neg_of_add_eq_zero_left H)

theorem jordan_parabolic_alignment (d r κ u v : ℂ) (hd : d≠0) (hκ : κ≠0) :
    (d*(u-v)=0 ∧ d*(r*(u-v)+κ*u*v)=0) ↔ u=0 ∧ v=0 := by
  constructor
  · rintro ⟨F,G⟩
    have uv := sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_left hd)
    subst u
    have S := (mul_eq_zero.mp G).resolve_left hd
    simp only [sub_self,mul_zero,zero_add] at S
    have E : κ*(v*v)=0 := by simpa [mul_assoc] using S
    have h := (mul_eq_zero.mp E).resolve_left hκ
    have v' : v=0 := (mul_eq_zero.mp h).elim id id
    exact ⟨v',v'⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem jordan_central_alignment (d r u v : ℂ) (hd : d≠0) :
    (d*(u-v)=0 ∧ d*(r*(u-v))=0) ↔ u=v := by
  constructor
  · rintro ⟨F,_⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_left hd)
  · rintro rfl
    simp

def parabolicCondition (d r κ : ℂ) (R : ℝ) : ℝ :=
  (1+2*(‖r‖+‖κ‖*R)^2/‖κ‖^2+2/‖κ‖^2)/‖d‖^2

lemma parabolic_condition_positive (d r κ : ℂ) (R : ℝ)
    (hd : d≠0) (hκ : κ≠0) : 0<parabolicCondition d r κ R := by
  unfold parabolicCondition
  have K : 0<‖κ‖^2 := pow_pos (norm_pos_iff.mpr hκ) _
  have D : 0<‖d‖^2 := pow_pos (norm_pos_iff.mpr hd) _
  positivity

theorem jordan_parabolic_coercive (d r κ u v : ℂ) (R : ℝ)
    (hd : d≠0) (hκ : κ≠0) (hR : ‖v‖≤R) :
    ‖u-v‖^2+‖v‖^4 ≤ parabolicCondition d r κ R *
      (‖d*(u-v)‖^2+‖d*(r*(u-v)+κ*u*v)‖^2) := by
  let a := u-v
  let b := r*a+κ*u*v
  let P := ‖r‖+‖κ‖*R
  let K := ‖κ‖^2
  have Kpos : 0<K := pow_pos (norm_pos_iff.mpr hκ) _
  have Dpos : 0<‖d‖^2 := pow_pos (norm_pos_iff.mpr hd) _
  have Pnon : 0≤P := by
    unfold P
    exact add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg v).trans hR))
  have E : κ*v^2=b-(r+κ*v)*a := by unfold b a;ring
  have A : ‖r+κ*v‖≤P := by
    unfold P
    calc
      _ ≤ ‖r‖+‖κ*v‖ := norm_add_le ..
      _ ≤ _ := by rw [norm_mul];gcongr
  have H : ‖κ‖*‖v‖^2≤‖b‖+P*‖a‖ := by
    rw [←norm_pow,←norm_mul,E]
    calc
      _ ≤ ‖b‖+‖(r+κ*v)*a‖ := norm_sub_le ..
      _ ≤ _ := by rw [norm_mul];gcongr
  have S : (‖κ‖*‖v‖^2)^2≤(‖b‖+P*‖a‖)^2 :=
    pow_le_pow_left₀ (by positivity) H _
  have L : K*‖v‖^4≤2*(‖b‖^2+P^2*‖a‖^2) := by
    dsimp only [K]
    nlinarith only [S,sq_nonneg (‖b‖-P*‖a‖)]
  have V : ‖v‖^4≤(2*(‖b‖^2+P^2*‖a‖^2))/K := by
    apply (le_div_iff₀ Kpos).mpr
    simpa only [mul_comm] using L
  have M : ‖a‖^2+‖v‖^4≤(1+2*P^2/K+2/K)*(‖a‖^2+‖b‖^2) := by
    calc
      _ ≤ ‖a‖^2+2*(‖b‖^2+P^2*‖a‖^2)/K := add_le_add_left V _
      _ ≤ _ := by
        apply (le_of_sub_nonneg)
        have E : (1+2*P^2/K+2/K)*(‖a‖^2+‖b‖^2)-
            (‖a‖^2+2*(‖b‖^2+P^2*‖a‖^2)/K)=
            ‖b‖^2+2*P^2/K*‖b‖^2+2/K*‖a‖^2 := by
          field_simp [Kpos.ne'];ring
        rw [E];positivity
  change ‖a‖^2+‖v‖^4≤
    ((1+2*P^2/K+2/K)/‖d‖^2)*(‖d*a‖^2+‖d*b‖^2)
  rw [norm_mul,norm_mul,mul_pow,mul_pow,←mul_add]
  have E : ((1+2*P^2/K+2/K)/‖d‖^2)*(‖d‖^2*(‖a‖^2+‖b‖^2))=
      (1+2*P^2/K+2/K)*(‖a‖^2+‖b‖^2) := by field_simp [Dpos.ne']
  rwa [E]

theorem actual_jordan_face_alignment (X Y U V : Frame) (z0 z1 : Spinor)
    (r κ u v : ℂ) (hd : areaDet z0 z1≠0)
    (hκ : κ≠0)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=spinAdd (scale κ z0) (scale r z1)) :
    (areaDet (transport U (matchedEigenChart X U z0 z1 v))
      (transport X (affineEigenChart z0 z1 u))=0 ∧
      areaDet (transport V (matchedEigenChart X U z0 z1 v))
      (transport Y (affineEigenChart z0 z1 u))=0) ↔ u=0 ∧ v=0 := by
  rw [front_determinant_coordinates,jordan_back_determinant X Y U V z0 z1 r κ h0 h1]
  exact jordan_parabolic_alignment _ _ _ _ _ hd hκ

#print axioms jordan_back_determinant
#print axioms jordan_parabolic_sign
#print axioms jordan_parabolic_coercive
#print axioms actual_jordan_face_alignment
end
end LQG.SpinFoam.Melon
