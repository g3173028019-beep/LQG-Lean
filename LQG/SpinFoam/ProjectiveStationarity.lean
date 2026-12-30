import LQG.SpinFoam.PhaseDifferential

/-! Stationarity on the actual two-real-dimensional CP¹ chart. The missing
radial and phase directions are not extra critical hypotheses: homogeneity
kills them. Positive doubled spin gives an invertible 2×2 slope matrix for
every real principal-series parameter. -/
namespace LQG.SpinFoam
open Complex
open scoped ComplexConjugate
noncomputable section

theorem transport_spinLine (X : Frame) (z w : Spinor) (s : ℝ) :
    transport X (spinLine z w s)=spinLine (transport X z) (transport X w) s := by
  apply Prod.ext <;> simp [spinLine,transport] <;> ring

def tangentGap (X Y : Frame) (z w : Spinor) : ℂ :=
  covSlope (transport Y z) (transport Y w) - covSlope (transport X z) (transport X w)

theorem tangentGap_scale (X Y : Frame) (z w : Spinor) (c : ℂ) :
    tangentGap X Y z (scale c w)=c*tangentGap X Y z w := by
  simp only [tangentGap,covSlope,transport_scale,herm_scale_right]
  ring

theorem tangentGap_add (X Y : Frame) (z w v : Spinor) :
    tangentGap X Y z (w+v)=tangentGap X Y z w + tangentGap X Y z v := by
  have h (T : Frame) : transport T (w+v)=transport T w +transport T v := by
    apply Prod.ext <;> simp [transport] <;> ring
  have k (b t r : Spinor) : herm b (t+r)=herm b t+herm b r := by simp [herm];ring
  simp only [tangentGap,covSlope,h,k]
  ring

theorem tangentGap_radial (X Y : Frame) {z : Spinor} (hz : z≠(0,0)) :
    tangentGap X Y z z=0 := by
  have hp (T : Frame) : (sizeSq (transport T z):ℂ) ≠ 0 :=
    by exact_mod_cast (sizeSq_pos (transport_ne_zero T hz)).ne'
  simp [tangentGap,covSlope,herm_self_size,hp]

theorem phase_tests_separate (n : ℕ) (p : ℝ) (d : ℂ)
    (hr : spinPhaseSlope (n+1) p d = 0) (hi : spinPhaseSlope (n+1) p (I*d)=0) : d=0 := by
  simp only [spinPhaseSlope,Complex.mul_im,Complex.mul_re,I_re,I_im,zero_mul,one_mul,
    zero_add,zero_sub] at hr hi
  let N : ℝ := (n+1:ℕ)
  have hn : 0 < N := by dsimp [N];positivity
  have hp : 0 < N^2+(2*p)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hn) (sq_nonneg _)
  change N*d.im+2*p*d.re=0 at hr
  change N*d.re+2*p* -d.im=0 at hi
  have hx : (N^2+(2*p)^2)*d.re=0 := by linear_combination N*hi+2*p*hr
  have hy : (N^2+(2*p)^2)*d.im=0 := by linear_combination N*hr-2*p*hi
  exact Complex.ext ((mul_eq_zero.mp hx).resolve_left hp.ne') ((mul_eq_zero.mp hy).resolve_left hp.ne')

def directionalWedge (n : ℕ) (p : ℝ) (X Y : Frame) (z w xi eta : Spinor) (s : ℝ) : ℂ :=
  coherentKernel n p (transport X (spinLine z w s)) (transport Y (spinLine z w s)) xi eta

theorem criticalChart_iff (n : ℕ) (p : ℝ) (X Y : Frame) (u : ℂ) {xi eta : Spinor}
    (hxi : sizeSq xi=1) (heta : sizeSq eta=1) (hmax : lorentzRatio X Y (1,u) xi eta=1) :
    (deriv (directionalWedge (n+1) p X Y (1,u) (0,1) xi eta) 0=0 ∧
     deriv (directionalWedge (n+1) p X Y (1,u) (scale I (0,1)) xi eta) 0=0) ↔
    ∀ w, tangentGap X Y (1,u) w = 0 := by
  have hz : (1,u) ≠ ((0,0):Spinor) := by simp
  obtain ⟨ha,hb⟩ := (saturated_iff_aligned X Y hz hxi heta).mp hmax
  let K := coherentKernel (n+1) p (transport X (1,u)) (transport Y (1,u)) xi eta
  have hK : K≠0 := by
    intro hk
    have hh := coherentKernel_normSq (n+1) p (transport X (1,u)) (transport Y (1,u)) xi eta
    change normSq K=lorentzRatio X Y (1,u) xi eta ^ (n+1) at hh
    simp [hk,hmax] at hh
  have dir (w : Spinor) :
    deriv (directionalWedge (n+1) p X Y (1,u) w xi eta) 0=0 ↔ spinPhaseSlope (n+1) p (tangentGap X Y (1,u) w)=0 := by
    have hd := full_wedge_tangent n p (transport X w) (transport Y w)
      (transport_ne_zero X hz) (transport_ne_zero Y hz) ha hb
    change deriv (fun s => coherentKernel (n+1) p (transport X (spinLine (1,u) w s)) (transport Y (spinLine (1,u) w s)) xi eta) 0=0 ↔ _
    simp only [transport_spinLine]
    rw [hd.deriv]
    change K*(I*↑(spinPhaseSlope (n+1) p (tangentGap X Y (1,u) w)))=0 ↔ _
    simp [hK,I_ne_zero]
  rw [dir,dir,tangentGap_scale]
  constructor
  · rintro ⟨hr,hi⟩ w
    have H := phase_tests_separate n p _ hr hi
    have split : w = scale w.1 (1,u) + scale (w.2-w.1*u) (0,1) := by
      apply Prod.ext <;> simp [scale]
    rw [split,tangentGap_add,tangentGap_scale,tangentGap_scale,tangentGap_radial X Y hz,H]
    ring
  · intro h
    simp [h,spinPhaseSlope]

#print axioms phase_tests_separate
#print axioms criticalChart_iff
end
end LQG.SpinFoam
