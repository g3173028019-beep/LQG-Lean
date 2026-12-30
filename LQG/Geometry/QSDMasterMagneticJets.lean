import LQG.Geometry.CliffordGraspPolynomial

/- First-order calculus behind bounded [h,K] on a regular-volume magnetic packet.
The first block is valid in a *noncommutative* ring: the two indicated
commutations hold only after taking the old-flux principal symbol; no blanket
commutation of angular spinor slots is built into the algebra. -/
namespace LQG.Geometry.QSDMasterMagneticJets
open Lean.Grind
namespace Algebra
variable {A : Type} [Ring A]
local instance : Std.Associative (fun a b : A => a+b) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative (fun a b : A => a+b) := ⟨Semiring.add_comm⟩
def dPow (q dq:A) : Nat → A
 | 0 => 0
 | n+1 => dPow q dq n * q + q^n * dq
theorem dPow_add (q a b:A) (n:Nat) :
 dPow q (a+b) n = dPow q a n + dPow q b n := by
 induction n with
 | zero => simp only [dPow,Semiring.add_zero]
 | succ n ih =>
   simp only [dPow,ih,Semiring.left_distrib,Semiring.right_distrib]
   ac_rfl

/-- The first coefficients of the two products V_new E and E V_old.
p and r may be arbitrary (unequal) quantization corrections of their
common leading products. The cancellation does not need a Poisson-bracket formula. -/
def leftFirst (v e vn e1 p:A) := v*e1 + vn*e + p
def rightFirst (v e vo e1 r:A) := e1*v + e*vo + r
theorem no_first_shift (v e vn vo e1 dv de p r:A)
 (olde : v*de=de*v) (fresh : dv*e=e*dv) :
 leftFirst v e (vn+dv) (e1+de) p + rightFirst v e vo e1 r =
 leftFirst v e vn e1 p + rightFirst v e (vo+dv) (e1+de) r := by
 simp only [leftFirst,rightFirst,Semiring.left_distrib,Semiring.right_distrib,olde,fresh]
 ac_rfl
#print axioms dPow_add
#print axioms no_first_shift
end Algebra
namespace Packet
open LQG.Geometry.CliffordGraspPolynomial
variable {X R C :Type} [CommRing R]
def shifted (L:Op X R) (w:R) (f:W X R) : W X R := sub (L.run f) (sc w f)
def rep (f:A→A) (n:Nat) (x:A) : A := match n with
 | 0 => x
 | m+1 => f (rep f m x)
theorem shifted_scale (L:Op X R) (w b:R) (f:W X R) :
 shifted L w (sc b f) = sc b (shifted L w f) := by
 funext x
 simp only [shifted,scale,sub,sc]
 grind
/-- If (W_B−w) maps each old regular packet to h times its next exact polynomial
packet, the full n-th central moment has precisely h^n, not merely O(h) at all orders. -/
theorem all_centered (L:Op X R) (w h:R) (k:C→W X R) (d:C→C)
 (hone:∀a, shifted L w (k a)=sc h (k (d a))) (n:Nat) (a:C) :
 rep (shifted L w) n (k a) = sc (h^n) (k (rep d n a)) := by
 induction n with
 | zero =>
   funext x
   simp only [rep,sc,Semiring.pow_zero,Semiring.one_mul]
 | succ n ih =>
   simp only [rep,ih,shifted_scale,hone]
   funext x
   simp only [sc,Semiring.pow_succ]
   grind
#print axioms shifted_scale
#print axioms all_centered
end Packet
end LQG.Geometry.QSDMasterMagneticJets
