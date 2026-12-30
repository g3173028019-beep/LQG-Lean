import Std
/-! Upper-half-plane two-child cavity recursion retaining an arbitrary
real, spin-dependent diagonal and both nonnegative squared edge amplitudes.
Green values are stored as re−i·loss. Its Schur input X+iY always has
Y≥Im(z)>0, so no finite cone requires a branch prescription at a
putative child pole. Includes the sharp unit source resolvent bound. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
structure Point (R:Type) where
  re:R
  loss:R

section
variable {R S:Type} [Field R]
def Q (X Y:R):R:=X^2+Y^2
def invert (X Y:R):Point R:=⟨X*(Q X Y)⁻¹,Y*(Q X Y)⁻¹⟩
def Xpart (shift:R) (u v:R) (a b:Point R):R:=shift-(u*a.re+v*b.re)
def Ypart (r:R) (u v:R) (a b:Point R):R:=r+(u*a.loss+v*b.loss)
def green (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R) : Nat→S→Point R
  | 0,s=>invert (shift s) r
  | m+1,s=>
    let a:=green next shift w r m (next s true)
    let b:=green next shift w r m (next s false)
    invert (Xpart (shift s) (w s true) (w s false) a b) (Ypart r (w s true) (w s false) a b)
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem q_pos (X Y:R) (hy:0<Y) : 0<Q X Y := by
  have xx:=OrderedRing.sq_nonneg (a:=X)
  have yy:=OrderedRing.sq_pos (Preorder.ne_of_gt hy)
  unfold Q;grind
theorem scalar_inverse (X Y:R) (hy:0<Y) :
    X*(invert X Y).re+Y*(invert X Y).loss=1 ∧
    Y*(invert X Y).re-X*(invert X Y).loss=0 := by
  have z:=Field.mul_inv_cancel (Preorder.ne_of_gt (q_pos X Y hy))
  constructor
  · change X*(X*(Q X Y)⁻¹)+Y*(Y*(Q X Y)⁻¹)=1
    calc
      _ = (X^2+Y^2)*(Q X Y)⁻¹ := by grind
      _ = _ := z
  · dsimp [invert];grind
theorem im_strict (X Y:R) (hy:0<Y) : 0<(invert X Y).loss :=
  OrderedRing.mul_pos hy (Field.IsOrdered.inv_pos_iff.mpr (q_pos X Y hy))
theorem abs_identity (X Y:R) (hy:0<Y) :
    Q X Y*((invert X Y).re^2+(invert X Y).loss^2)=1 := by
  have e:=Field.mul_inv_cancel (Preorder.ne_of_gt (q_pos X Y hy))
  change Q X Y*((X*(Q X Y)⁻¹)^2+(Y*(Q X Y)⁻¹)^2)=1
  calc
    _ = (Q X Y*(Q X Y)⁻¹)*((X^2+Y^2)*(Q X Y)⁻¹) := by grind
    _ = _ := by change (Q X Y*(Q X Y)⁻¹)*(Q X Y*(Q X Y)⁻¹)=1;rw [e,Semiring.mul_one]

/-- For a fixed nonreal probing frequency, every finite Schur denominator
has the same sign, with a damping margin at least r, irrespective of the
real diagonal or cutoff. -/
theorem loss_positive (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (m:Nat) (s:S):
    0<(green next shift w r m s).loss := by
  induction m generalizing s with
  | zero=>exact im_strict _ _ hr
  | succ m ih=>
    apply im_strict
    have u:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (ih (next s true)))
    have v:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (ih (next s false)))
    unfold Ypart;grind

theorem uniform_disk (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (m:Nat) (s:S) :
    r^2*((green next shift w r m s).re^2+(green next shift w r m s).loss^2)≤1 := by
  have bound (X Y:R) (h:r≤Y):r^2*((invert X Y).re^2+(invert X Y).loss^2)≤1 := by
    have hy:=Std.lt_of_lt_of_le hr h
    have hs:=OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr h) (show 0≤Y+r by grind)
    have x0:=OrderedRing.sq_nonneg (a:=X)
    have q:r^2≤Q X Y:=by unfold Q;grind
    have y0:=OrderedRing.sq_nonneg (a:=(invert X Y).re)
    have z0:=OrderedRing.sq_nonneg (a:=(invert X Y).loss)
    have e:=OrderedRing.mul_le_mul_of_nonneg_right q (show 0≤(invert X Y).re^2+(invert X Y).loss^2 by grind)
    rwa [abs_identity X Y hy] at e
  cases m with
  | zero=>apply bound;grind
  | succ m=>
    apply bound
    have u:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s true)))
    have v:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s false)))
    unfold Ypart;grind
end
#print axioms scalar_inverse
#print axioms loss_positive
#print axioms uniform_disk
end LQG.Canonical.ConeHP
