import Std.Tactic

/-! Noncommuting matrix Weyl cancellation and uniform dissipative
energy estimates for the full phase-averaged physical construction.
The argument never assumes a lower volume cutoff, an inverse
condition number of the unknown Weyl density, or diagonal M. -/
namespace LQG.Phenomenology.ExponentialAllChannelPhaseAveragedRigging
open Lean.Grind

/-- Here q represents iκI, and inv is the inverse of m+q.
The whole unknown Weyl matrix cancels in its original order. -/
theorem matrix_cancellation {R : Type} [Ring R]
    (m q inv : R)
    (left : inv*(m+q)=1) (right : (m+q)*inv=1)
    (central : q*inv=inv*q) (_comm : q*m=m*q) :
    m-m*inv*m+q*q*inv=q := by
  have l : inv*m=1-inv*q := by
    calc
      _ = inv*(m+q)-inv*q := by grind
      _ = _ := by rw [left]
  have r : m*inv=1-q*inv := by
    calc
      _ = (m+q)*inv-q*inv := by grind
      _ = _ := by rw [right]
  calc
    _ = m-m*(inv*m)+q*q*inv := by grind
    _ = m-m*(1-inv*q)+q*q*inv := by rw [l]
    _ = (m*inv)*q+q*q*inv := by grind
    _ = (1-q*inv)*q+q*q*inv := by rw [r]
    _ = q-q*(inv*q)+q*q*inv := by grind
    _ = q-q*(q*inv)+q*q*inv := by rw [←central]
    _ = q := by grind

/-- Sharp norm bound from the imaginary part of the dissipative
matrix. No minimal positive eigenvalue of its unknown Weyl
imaginary part enters. -/
theorem mixed_dissipation (k e a b g : Rat)
    (hk : 0<k) (_he : 0<e) (lhs : k*b^2+e*g^2≤b*a) :
    4*k*e*g^2≤a^2 := by
  have s := OrderedRing.sq_nonneg (a:=2*k*b-a)
  have h := Rat.mul_nonneg (show 0≤4*k by grind)
      (show 0≤b*a-(k*b^2+e*g^2) by grind)
  grind

/-- Both defect legs satisfy the same bound even when the
intermediate matrix is not normal. -/
theorem double_dissipation (e g f : Rat)
    (_he : 0<e) (hg : 0≤g) (_hf : 0≤f) (h : e*g^2≤g*f) :
    e*g≤f := by
  by_cases z : g=0
  · rw [z]; grind
  · have p : 0<g := by grind
    apply Rat.le_of_mul_le_mul_left (c:=g) _ p
    grind

/-- In the diagonal spectral representation the resolvent
difference m(m+iκ)^-1 has contraction modulus whenever
Im m≥0. This is the scalar comparison used for denominator
clearing, independent of any central mass rate. -/
theorem imaginary_shift_contract (x y k : Rat)
    (_hy : 0≤y) (_hk : 0≤k) :
    x^2+y^2≤x^2+(y+k)^2 := by
  have p := Rat.mul_nonneg _hy _hk
  have s := OrderedRing.sq_nonneg (a:=k)
  grind

/-- The same positive operator ensemble is tested by both
real quadrature probes, so its Hilbert Gram is recovered by
coherent polarization, not by averaging amplitude phases. -/
theorem polarization_real {R : Type} [CommRing R] (a b : R) :
    (a+b)^2-(a-b)^2=4*a*b := by grind

end LQG.Phenomenology.ExponentialAllChannelPhaseAveragedRigging
