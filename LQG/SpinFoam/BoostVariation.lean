import LQG.SpinFoam.WedgeCurve
import LQG.SpinFoam.NodeClosure
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Noncompact tetrahedral variations. These are derivatives along
the three true exp(t σ_k/2) ∈ SL₂(ℂ), not compact rotations. The radial
label p, rather than the spin j, weighs the outward boundary normal. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem boost_zero_act (k : Fin 3) (a : Spinor) : transport (LightlikePort.boostCurve k 0) a=a := by
  rw [(LightlikePort.isCurveThrough_boostCurve k).1]
  apply Prod.ext <;> simp [transport]

theorem boost_spin_deriv (k : Fin 3) (a : Spinor) :
    HasDerivAt (fun t => transport (LightlikePort.boostCurve k t) a)
      (scale (1/2) (axisSpin k a)) 0 := by
  let m := LightlikePort.boostGen k
  have h (i j : Fin 2) :
      HasDerivAt (fun t : ℝ => conj ((LightlikePort.boostCurve k t).val i j)) (conj (m i j)) 0 :=
    ((LightlikePort.isCurveThrough_boostCurve k).2 i j).star
  have hh (i : Fin 2) := ((h 0 i).mul_const a.1).fun_add ((h 1 i).mul_const a.2)
  apply ((hh 0).prodMk (hh 1)).congr_deriv
  fin_cases k <;> apply Prod.ext <;> simp [m,LightlikePort.boostGen,LightlikePort.pauli,
    axisSpin,act,scale,map_ofNat] <;> ring

theorem boosted_slope {a xi : Spinor} (k : Fin 3) (ha : a≠(0,0)) (hx : sizeSq xi=1)
    (H : ∃ c,xi=scale c a) :
    covSlope a (scale (1/2) (axisSpin k a))=(boundaryAxis k xi:ℂ)/2 := by
  obtain ⟨d,hd⟩ := spinor_unalign hx H
  have hn : d ≠ 0 := by rintro rfl; simp [hd,scale] at ha
  have M : axisSpin k (scale d xi)=scale d (axisSpin k xi) := act_scale _ _ _
  rw [hd,covSlope,M,herm_scale_left,herm_scale_right,herm_scale_right,
    sizeSq_scale,hx,mul_one,pauli_expect,normSq_eq_conj_mul_self]
  have hh : conj d≠0 := by simpa using hn
  field_simp


theorem zero_slope (b : Spinor) : covSlope b 0=0 := by simp [covSlope,herm]

theorem boost_source_deriv (n : ℕ) (p : ℝ) {a b xi eta : Spinor} (k : Fin 3)
    (ha : a≠(0,0)) (hb : b≠(0,0)) (ux : sizeSq xi=1)
    (hx : ∃ c,xi=scale c a) (hy : ∃ c,antipode eta=scale c b) :
    HasDerivAt (fun t => coherentKernel (n+1) p (transport (LightlikePort.boostCurve k t) a) b xi eta)
      (coherentKernel (n+1) p a b xi eta * (-I*(↑(p*boundaryAxis k xi):ℂ))) 0 := by
  have h := actual_wedge_orbit_deriv n p xi eta (boost_spin_deriv k a) (hasDerivAt_const (0:ℝ) b)
    (by simpa only [boost_zero_act] using ha) hb (by simpa only [boost_zero_act] using hx) hy
  simp only [boost_zero_act,zero_slope,zero_sub,boosted_slope k ha ux hx] at h
  apply h.congr_deriv
  congr 1
  simp only [spinPhaseSlope,Complex.neg_re,Complex.neg_im,← ofReal_ofNat (n:=2),
    ←ofReal_div,ofReal_re,ofReal_im,neg_zero,mul_zero,zero_add]
  push_cast
  ring

theorem boost_target_deriv (n : ℕ) (p : ℝ) {a b xi eta : Spinor} (k : Fin 3)
    (ha : a≠(0,0)) (hb : b≠(0,0)) (uy : sizeSq eta=1)
    (hx : ∃ c,xi=scale c a) (hy : ∃ c,antipode eta=scale c b) :
    HasDerivAt (fun t => coherentKernel (n+1) p a (transport (LightlikePort.boostCurve k t) b) xi eta)
      (coherentKernel (n+1) p a b xi eta * (-I*(↑(p*boundaryAxis k eta):ℂ))) 0 := by
  have h := actual_wedge_orbit_deriv n p xi eta (hasDerivAt_const (0:ℝ) a) (boost_spin_deriv k b)
    ha (by simpa only [boost_zero_act] using hb) hx (by simpa only [boost_zero_act] using hy)
  simp only [boost_zero_act,zero_slope,sub_zero,boosted_slope k hb ((sizeSq_antipode eta).trans uy) hy,
    bloch_antipode,ofReal_neg] at h
  apply h.congr_deriv
  congr 1
  simp only [spinPhaseSlope,← ofReal_neg,← ofReal_ofNat (n:=2),← ofReal_div,
    ofReal_re,ofReal_im,mul_zero,zero_add]
  push_cast
  ring

#print axioms boost_spin_deriv
#print axioms boost_source_deriv
#print axioms boost_target_deriv
end
end LQG.SpinFoam
