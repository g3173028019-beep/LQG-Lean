import LQG.Canonical.ChangingSpinCavityDifference
import LQG.Canonical.ChangingSpinCavityWard
/-! Uniform-in-diagonal high-frequency truncation theorem: for any deeper
K>M, the root-resolvent error is at most the FIRST omitted shell moment
times (Im z)^−(2M+3). Reproduces the doubled walk distance, rather than
losing half of the exponent to a norm bound on the whole column. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
variable {K R S:Type} [Field R] [CommRing K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Magnitude (K R:Type) [CommRing K] [Field R] [LE R] where
  norm:K→R
  nn:∀z,0≤norm z
  product:∀x y,norm (x*y)=norm x*norm y
  triangle:∀x y,norm (x+y)≤norm x+norm y
  neg:∀x,norm (-x)=norm x

def firstShell (next:S→Bool→S) (w:S→Bool→R):Nat→S→R
  | 0,_=>1
  | m+1,s=>w s true*firstShell next w m (next s true)+w s false*firstShell next w m (next s false)

private theorem mul_both {a b c d:R}(h:a≤b)(e:c≤d)(hc:0≤c)(hb:0≤b):a*c≤b*d :=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right h hc) (OrderedRing.mul_le_mul_of_nonneg_left e hb)

private theorem qbound (L:Lift R K) (B:Magnitude K R) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R)
    (r:R)(hr:0<r)(hw:∀s b,0≤w s b) (coord:∀p,B.norm (value L p)^2=size p)
    (m:Nat)(s:S):B.norm (scalar L next shift w r m s)≤r⁻¹ := by
  let p:=green next shift w r m s
  have h:=uniform_disk next shift w r hr hw m s
  change r^2*size p≤1 at h
  rw [←coord] at h
  have bound:r*B.norm (value L p)≤1:=by
    by_cases u:r*B.norm (value L p)≤1
    · exact u
    · have gt:1<r*B.norm (value L p):=by grind
      have pos:0<r*B.norm (value L p):=by grind
      have q:=OrderedRing.mul_lt_mul_of_pos_right gt pos
      grind
  have z:=Field.inv_mul_cancel (Preorder.ne_of_gt hr)
  have scale:=OrderedRing.mul_le_mul_of_nonneg_left bound
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr))
  rw [←Semiring.mul_assoc,z,Semiring.one_mul,Semiring.mul_one] at scale;exact scale

theorem cutoff_majorant (L:Lift R K) (B:Magnitude K R) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R)
    (r:R)(hr:0<r)(hw:∀s b,0≤w s b) (coord:∀p,B.norm (value L p)^2=size p)
    (wr:∀s b,B.norm (L.f (w s b))=w s b) (m n:Nat) (hn:m<n) (s:S) :
    B.norm (scalar L next shift w r m s-scalar L next shift w r n s)≤
      firstShell next w (m+1) s*(r⁻¹)^(2*m+3) := by
  let A:=scalar L next shift w r
  let E:=selfEnergy next (kw L w) A
  let t:=r⁻¹
  have t0:0≤t:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr)
  have Q(k:Nat)(s:S): B.norm (A k s)≤t:=qbound L B next shift w r hr hw coord k s
  have factor(j k:Nat)(s:S):B.norm (A j s-A k s)≤(t*t)*B.norm (E j s-E k s):=by
    have dl:=difference L next shift w r hr hw j k s
    change A j s-A k s=(A j s*A k s)*(E j s-E k s) at dl
    rw [dl,B.product,B.product]
    exact OrderedRing.mul_le_mul_of_nonneg_right
      (mul_both (Q j s) (Q k s) (B.nn _) t0) (B.nn _)
  have wt:0≤t*t:=OrderedRing.mul_nonneg t0 t0
  induction m generalizing n s with
  | zero =>
    cases n with
    | zero=>omega
    | succ k=>
      have e:=factor 0 (k+1) s
      let u:=w s true;let v:=w s false
      let i:=next s true;let j:=next s false
      change _≤(t*t)*B.norm (0-(L.f u*A k i+L.f v*A k j)) at e
      have zero_sub (z:K):0-z= -z:=by grind
      rw [zero_sub,B.neg] at e
      have b0:=B.triangle (L.f u*A k i) (L.f v*A k j)
      simp only [B.product] at b0
      change B.norm _≤B.norm (L.f (w s true))*B.norm (A k i)+B.norm (L.f (w s false))*B.norm (A k j) at b0
      rw [wr,wr] at b0
      have u0:=OrderedRing.mul_le_mul_of_nonneg_left (Q k i) (hw s true)
      have v0:=OrderedRing.mul_le_mul_of_nonneg_left (Q k j) (hw s false)
      have b:B.norm (L.f u*A k i+L.f v*A k j)≤u*t+v*t:=by dsimp only [u,v] at *;grind
      have z:=OrderedRing.mul_le_mul_of_nonneg_left b wt
      change B.norm (A 0 s-A (k+1) s)≤(u*1+v*1)*t^3
      grind
  | succ m ih=>
    cases n with
    | zero=>omega
    | succ k=>
      have e:=factor (m+1) (k+1) s
      let i:=next s true;let j:=next s false
      let u:=w s true;let v:=w s false
      let F:=firstShell next w (m+1)
      let p:=t^(2*m+3)
      have U:=ih k (by omega) i
      have V:=ih k (by omega) j
      change B.norm (A m i-A k i)≤F i*p at U
      change B.norm (A m j-A k j)≤F j*p at V
      have diff:E (m+1) s-E (k+1) s=L.f u*(A m i-A k i)+L.f v*(A m j-A k j):=by
        change (_*_+_*_)-(_*_+_*_)=_;grind
      rw [diff] at e
      have b0:=B.triangle (L.f u*(A m i-A k i)) (L.f v*(A m j-A k j))
      simp only [B.product] at b0
      change B.norm _≤B.norm (L.f (w s true))*_+B.norm (L.f (w s false))*_ at b0
      rw [wr,wr] at b0
      have u0:=OrderedRing.mul_le_mul_of_nonneg_left U (hw s true)
      have v0:=OrderedRing.mul_le_mul_of_nonneg_left V (hw s false)
      have b:B.norm (L.f u*(A m i-A k i)+L.f v*(A m j-A k j))≤u*(F i*p)+v*(F j*p):=by dsimp only [u,v] at *;grind
      have eq:t^(2*(m+1)+3)=p*t*t:=by
        rw [show 2*(m+1)+3=(2*m+3)+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ]
      have z:=OrderedRing.mul_le_mul_of_nonneg_left b wt
      change B.norm (A (m+1) s-A (k+1) s)≤(u*F i+v*F j)*t^(2*(m+1)+3)
      rw [eq];grind
#print axioms cutoff_majorant
end LQG.Canonical.ConeHP
