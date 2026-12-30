import LQG.SpinFoam.CoherentConvolution
import LQG.SpinFoam.FrameCartanMidpoint

/-! A single Haar rotation of a unit boundary spinor has exact fundamental
overlap moment E[|⟨z,Uξ⟩|^(2k)] = 1/(k+1). This is derived from the actual
normalized SU(2) Haar convolution and will be used at two independent
ends of a Lorentzian face, without rotating the other nine faces independently. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Edge
open scoped ComplexConjugate
noncomputable section

def polarMoment (n:ℕ) (z:Spinor)(g:SU2):ℝ:=‖herm z (ray g)‖^n
theorem polarMoment_cont (n:ℕ)(z:Spinor):Continuous (polarMoment n z):=by
  unfold polarMoment herm
  exact ((continuous_const.mul (continuous_fst.comp ray_cont)).add (continuous_const.mul (continuous_snd.comp ray_cont))).norm.pow n

theorem overlap_le_one {x y:Spinor} (hx:sizeSq x=1)(hy:sizeSq y=1):‖herm x y‖ ≤ 1:=by
  have h:=lagrange x y
  rw [hx,hy,mul_one,normSq_eq_norm_sq] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith only [h,normSq_nonneg (areaDet x y)])

theorem polar_even_moment (k:ℕ){z:Spinor}(hz:sizeSq z=1):
    (∫g,polarMoment (2*k) z g ∂H)=1/((k:ℝ)+1):=by
  have h:=reproduces_spinors k hz hz
  have form(g:SU2):herm z (ray g)^k*herm (ray g) z^k=(polarMoment (2*k) z g:ℂ):=by
    rw [herm_swap (ray g) z,←mul_pow,mul_comm _ (conj _),←normSq_eq_conj_mul_self]
    · simp [polarMoment,normSq_eq_norm_sq,pow_mul]
  simp_rw [form] at h
  rw [herm_self_size,hz,ofReal_one,one_pow,integral_complex_ofReal] at h
  apply (eq_div_iff (by positivity : (k:ℝ)+1≠0)).mpr
  apply ofReal_injective
  push_cast
  simpa only [mul_comm] using h

theorem polar_moment_le (n:ℕ){z:Spinor}(hz:sizeSq z=1):
    (∫g,polarMoment n z g ∂H) ≤ 1/(((n/2:ℕ):ℝ)+1):=by
  rw [←polar_even_moment (n/2) hz]
  apply integral_mono ((polarMoment_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((polarMoment_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro g
  exact pow_le_pow_of_le_one (norm_nonneg _) (overlap_le_one hz (ray_unit g)) (by omega)

theorem rotated_polar_bound (n:ℕ){z ξ:Spinor}(hz:sizeSq z=1)(hx:sizeSq ξ=1):
    (∫g:SU2,‖herm z (act g.val ξ)‖^n ∂H) ≤ 1/(((n/2:ℕ):ℝ)+1):=by
  let v:=lift ξ hx
  have h(g:SU2):‖herm z (act g.val ξ)‖^n=polarMoment n z (g*v):=by simp only [v,polarMoment,ray_mul,ray_lift]
  simp_rw [h]
  rw [integral_mul_right_eq_self]
  exact polar_moment_le n hz

#print axioms polar_even_moment
#print axioms rotated_polar_bound
end
end LQG.SpinFoam.Magnetic
