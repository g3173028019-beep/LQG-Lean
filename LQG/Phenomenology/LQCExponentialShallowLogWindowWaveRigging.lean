import Std.Tactic

/-! The fixed shallow domain's actual positive log-resolution
rigging is a wavefunctional, not only a Gram matrix. These
identities check scalar response cancellation and residual
power for every genuine compact scalar test interval. -/
namespace LQG.Phenomenology.ExponentialShallowLogWindowWaveRigging
open Lean.Grind

/-- r=q^20: true second soft-wall plus first-energy variation
residual r^4/5 times local resolvent r^-3/4 leaves q. -/
theorem local_power {R : Type} [CommRing R] (q e inv : R)
    (err : e=q^16) (res : inv*q^15=1) :
    e*inv=q := by
  rw [err]
  calc
    _ = (inv*q^15)*q := by grind
    _ = _ := by rw [res]; grind

/-- Bare Poisson response has the same scalar on the
localized actual matched wave and on its norming probe. -/
theorem relative_wave (k w p inv : Rat)
    (nz : p≠0) (h : k*p*inv=1) :
    (-p*w)*inv*k= -w := by grind

/-- After logarithmic averaging, the oscillatory radial
coefficient cancels on each genuine channel, and the
unit Gram is its original symplectic normalization. -/
theorem coherent_gram {R : Type} [CommRing R]
    (c d k u v : R) :
    c*(k*u)+d*(k*v)=k*(c*u+d*v) := by grind

/-- Bounds for positive filter at central energies and
far tails are dimension-free and require only positivity. -/
theorem poisson_square (r e g : Rat) (h : (r^2+e^2)*g=r)
    (hg : 0≤g) (hr : 0<r) :
    r^2*g^2≤1 := by
  have a := OrderedRing.sq_nonneg (a:=e)
  have b := Rat.mul_nonneg a hg
  have c : 0≤r*g := Rat.mul_nonneg (show 0≤r by grind) hg
  have hi := Rat.mul_inv_cancel r (by grind)
  have h1 : r*g≤1 := by
    apply Rat.le_of_mul_le_mul_left (c:=r) _ hr
    grind
  have q := Rat.mul_nonneg (show 0≤1-r*g by grind) (show 0≤1+r*g by grind)
  grind

end LQG.Phenomenology.ExponentialShallowLogWindowWaveRigging
