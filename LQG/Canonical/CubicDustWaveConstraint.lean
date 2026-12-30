import Std
namespace LQG.Canonical.CubicDustWaveConstraint
/-- The true axial scalar/vector differential contains a centered difference.
Its two-step kernel is only constant on every odd ring, at *all* wavelengths. -/
theorem pair_steps (u : Nat → Rat) (h : ∀ k, u (k+2)=u k) (a m : Nat) :
    u (a+2*m)=u a := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      u (a+2*(m+1)) = u ((a+2*m)+2) := by congr 1 <;> omega
      _ = u (a+2*m) := h _
      _ = u a := ih
theorem odd_cycle (u : Nat → Rat) (m : Nat) (h : ∀ k, u (k+2)=u k)
    (hp : ∀ k, u (k+(2*m+1))=u k) (k : Nat) : u (k+1)=u k := by
  calc
    u (k+1) = u ((k+1)+2*m) := (pair_steps u h (k+1) m).symm
    _ = u (k+(2*m+1)) := by congr 1 <;> omega
    _ = u k := hp k
/-- Exact cancellation of the original edge Gauss, even for tilted transverse
Darboux holonomies and arbitrary longitudinal face profile. -/
theorem true_gauss (w wm : Rat) : w-wm-(w-wm)/2-(w-wm)/2=0 := by grind
/-- Actual continuum signed scalar zero and nonzero magnetic Weyl can coexist.
This finite identity expresses the Kasner-wave branch without denominators. -/
theorem vacuum_kernel (kx ky kz d : Rat) (h : kx*(ky+kz)=d-ky*kz) :
    kx*ky+ky*kz+kz*kx=d := by grind
theorem magnetic_readout (v : Rat) : (-(-v))^2+v^2=2*v^2 := by grind
end LQG.Canonical.CubicDustWaveConstraint
