import LQG.Kinematics.KSQSDNearStretchedSmallCluster
import LQG.Kinematics.KSQSDSecondMixedStep

/-! Genuine repeated mixed small-up, large-down Euclidean
route: its leading transverse creation map is bidiagonal
and injective on every finite deficit. The companion
analysis compares it with the real ordinary graph word. -/
namespace LQG.Kinematics.KS.QSDRepeatedMixedBridge
open Lean.Grind

/-- The two consecutive signed volume charges never have
equal absolute value, including the exact zero branch. -/
theorem adjacent_charge_ne (m:Int) :
    Int.natAbs (m+1) ≠ Int.natAbs m := by omega

theorem adjacent_minus_charge_ne (m:Int) :
    Int.natAbs (m-1) ≠ Int.natAbs m := by omega

/-- All columns of the actual leading two-mode creation
map have nonzero first/last neighbor weights. The lower
bidiagonal rows therefore have a trivial kernel. -/
theorem bidiagonal_injective (n:Nat) (x a b:Nat→Rat)
    (hb:∀ p≤n,b p≠0)
    (h0:b 0*x 0=0)
    (h:∀ p<n,a p*x p+b (p+1)*x (p+1)=0) :
    ∀ p≤n,x p=0 := by
  intro p
  induction p with
  | zero =>
    intro _
    have hh:=hb 0 (by omega)
    grind
  | succ p ih =>
    intro hp
    have hx:=ih (by omega)
    have ht:=h p (by omega)
    have hn:=hb (p+1) (by omega)
    rw [hx] at ht
    grind

/-- The exact diagonal rescaling of adjacent coefficients
preserves both entries of every leading creation column. -/
theorem rescaled_column (r0 r1 s u v a b:Rat)
    (ha:r0*s=a) (hb:r1*s=b) :
    r0*(u*s)=a*u ∧ r1*(v*s)=b*v := by grind

/-- The kinematic deficit increments by one at each
selected actual small-up, large-down move. -/
theorem deficit_increment (small big d:Nat)
    (h:small=big+2*d) (hb:0<big) :
    small+1=(big-1)+2*(d+1) := by omega

/-- For d=j^(1/5), relative leading-error powers
d²/sqrt(j), d^(7/2)/j both vanish. Doubled powers
over common denominator ten are 4<5 and 7<10. -/
theorem uniform_path_power_margin :
    (4:Nat)<5 ∧ 7<10 := by decide +kernel

end LQG.Kinematics.KS.QSDRepeatedMixedBridge

