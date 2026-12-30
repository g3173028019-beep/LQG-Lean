import LQG.SpinFoam.ProjectiveStationarity
import LQG.SpinFoam.ReggeRapidity

/-! The second critical equation is derived from derivatives of the Lorentzian
projective integrand, not postulated as a spinor matching rule. Its eigenvalue
is the boost entering the logarithmic Regge phase. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem herm_adjoint_transport (X : Frame) (a w : Spinor) :
    herm a (transport X w)=herm (act X.val a) w := by
  simp [herm,act,transport]
  ring

theorem herm_separates_spinors {x y : Spinor} (h : ∀ w, herm x w = herm y w) : x=y := by
  apply Prod.ext
  · simpa [herm] using congrArg (starRingEnd ℂ) (h (1,0))
  · simpa [herm] using congrArg (starRingEnd ℂ) (h (0,1))

theorem critical_covector {X Y : Frame} {z : Spinor} (hs : ∀ w, tangentGap X Y z w=0) :
    scale (↑((sizeSq (transport X z))⁻¹):ℂ) (act X.val (transport X z)) =
    scale (↑((sizeSq (transport Y z))⁻¹):ℂ) (act Y.val (transport Y z)) := by
  apply herm_separates_spinors
  intro w
  have h := sub_eq_zero.mp (hs w)
  simp only [covSlope,herm_adjoint_transport] at h
  simp only [herm_scale_left,ofReal_inv,map_inv₀,conj_ofReal]
  simpa only [div_eq_mul_inv,mul_comm] using h.symm

theorem act_mul_frame (X Y : Frame) (z : Spinor) :
    act (X*Y).val z = act X.val (act Y.val z) := by
  apply Prod.ext <;> simp [act,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring
theorem transport_mul_frame (X Y : Frame) (z : Spinor) :
    transport (X*Y) z=transport Y (transport X z) := by
  apply Prod.ext <;> simp [transport,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

theorem gradient_boost_eigen {X Y : Frame} {z : Spinor} (hz : z≠(0,0))
    (hs : ∀ w, tangentGap X Y z w=0) :
    act (boostGram (X⁻¹*Y)) (transport X z)=
      scale (↑(sizeSq (transport Y z)/sizeSq (transport X z)):ℂ) (transport X z) := by
  let a := transport X z
  let b := transport Y z
  have hn : (sizeSq b:ℂ)≠0 := by exact_mod_cast (sizeSq_pos (transport_ne_zero Y hz)).ne'
  have D := congrArg (act X⁻¹.val) (critical_covector hs)
  simp only [act_scale,←act_mul_frame,inv_mul_cancel] at D
  have i1 : act (1:Frame).val a=a := by apply Prod.ext <;> simp [act]
  change scale (↑((sizeSq a)⁻¹):ℂ) (act (1:Frame).val a) =
    scale (↑((sizeSq b)⁻¹):ℂ) (act (X⁻¹*Y).val b) at D
  rw [i1] at D
  have hT : transport (X⁻¹*Y) a=b := by
    dsimp [a,b]
    rw [←transport_mul_frame,mul_inv_cancel_left]
  rw [boostGram_action,hT]
  change act (X⁻¹*Y).val b=scale (↑(sizeSq b/sizeSq a):ℂ) a
  have e := congrArg (scale (sizeSq b:ℂ)) D.symm
  simpa [scale,ofReal_div,ofReal_inv,div_eq_mul_inv,← mul_assoc,hn] using e

/-- No spinor matching equation on the boost is an extra hypothesis. The two
real derivatives are those on [1:u], and this works for the original and the
shifted EPRL prescriptions (indeed arbitrary real p). The boost is unsigned;
orientation consistency between different faces is not asserted. -/
theorem local_regge_from_stationary (n : ℕ) (p : ℝ) (X Y : Frame) (u : ℂ) {xi eta : Spinor}
    (hxi : sizeSq xi=1) (heta : sizeSq eta=1) (hmax : lorentzRatio X Y (1,u) xi eta=1)
    (hr : deriv (directionalWedge (n+1) p X Y (1,u) (0,1) xi eta) 0=0)
    (hi : deriv (directionalWedge (n+1) p X Y (1,u) (scale I (0,1)) xi eta) 0=0) :
    unsignedRapidity (X⁻¹*Y)=
      |Real.log (sizeSq (transport Y (1,u))/sizeSq (transport X (1,u)))| := by
  have hz : ((1,u):Spinor) ≠ (0,0) := by simp
  have h := (criticalChart_iff n p X Y u hxi heta hmax).mp ⟨hr,hi⟩
  exact unsignedRapidity_of_eigen _ (transport_ne_zero X hz)
    (div_pos (sizeSq_pos (transport_ne_zero Y hz)) (sizeSq_pos (transport_ne_zero X hz)))
    (gradient_boost_eigen hz h)

#print axioms critical_covector
#print axioms gradient_boost_eigen
#print axioms local_regge_from_stationary
end
end LQG.SpinFoam
