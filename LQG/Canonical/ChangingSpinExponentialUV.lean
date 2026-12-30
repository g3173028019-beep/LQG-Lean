import LQG.Canonical.ChangingSpinUVEnvelope
/-! The full Hamiltonian is unbounded, so there is no globally convergent
operator-norm Neumann series at fixed frequency. Nevertheless for EVERY
real diagonal, taking M≤Im(z)−4 guarantees an explicit exponentially
accurate bare response, uniform in every larger depth. This concerns a
joint high-frequency/cutoff regime, not the real axis or fixed z. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
variable {R K:Type} [Field R] [CommRing K] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
private theorem jmono (J:RatLift R) {x y:Rat} (h:x≤y):J.f x≤J.f y:=by
  have e:=J.nn (y-x) (by grind)
  have a:y=y-x+x:=by grind
  have b:=congrArg J.f a;rw [J.plus] at b;grind
private theorem jpow (J:RatLift R) (v:Rat) (k:Nat):J.f (v^k)=J.f v^k:=by
  induction k with
  | zero=>rw [Rat.pow_zero,Semiring.pow_zero,J.one]
  | succ k ih=>rw [Rat.pow_succ,Semiring.pow_succ,J.times,ih]
private theorem pp (a:R) (ha:0≤a) (n:Nat):0≤a^n:=by
  induction n with
  | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
  | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih ha
private theorem pmono (a b:R) (ha:0≤a) (h:a≤b) (n:Nat):a^n≤b^n:=by
  induction n with
  | zero=>simp only [Semiring.pow_zero];grind
  | succ n ih=>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have f:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
    exact Std.le_trans f (OrderedRing.mul_le_mul_of_nonneg_left h (pp b (by grind) n))
private theorem doublepow (a:R) (n:Nat):(a^2)^n=a^(2*n):=by
  induction n with
  | zero=>rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ n ih=>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rw [Semiring.pow_succ,ih,Semiring.pow_succ a (2*n+1),Semiring.pow_succ a (2*n)]
    grind
private theorem pow_unit (r:R) (hr:0<r) (n:Nat):r^n*(r⁻¹)^n=1:=by
  induction n with
  | zero=>rw [Semiring.pow_zero,Semiring.pow_zero,Semiring.mul_one]
  | succ n ih=>
    have one:=Field.mul_inv_cancel (Preorder.ne_of_gt hr)
    rw [Semiring.pow_succ,Semiring.pow_succ]
    calc
      _ = (r^n*(r⁻¹)^n)*(r*r⁻¹) := by grind
      _ = _ := by rw [ih,one,Semiring.mul_one]

theorem exponential (J:RatLift R) (L:Lift R K) (B:Magnitude K R) (shift:Nat→R) (r:R)
    (hr:0<r) (coord:∀p,B.norm (value L p)^2=size p)
    (wr:∀s b,B.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (m k:Nat) (hk:m<k) (band:J.f (m:Rat)+4≤r) :
    let A:=scalar L ShellRates.next shift (physicalRates J) r
    4^(m+1)*r*B.norm (A m 1-A k 1)≤1 := by
  let n:=m+1
  let A:=scalar L ShellRates.next shift (physicalRates J) r
  let S:=J.f (ShellRates.shell ShellRates.rate n 1)
  let t:=r⁻¹
  have h:=jmono J (ShellRates.bare_envelope n)
  have j3:J.f 3=(3:R):=by
    rw [show (3:Rat)=1+1+1 by decide +kernel,J.plus,J.plus,J.one];grind
  have j4:J.f 4=(4:R):=by
    rw [show (4:Rat)=3+1 by decide +kernel,J.plus,j3,J.one];grind
  rw [J.times,jpow,j4,jpow,jpow,J.plus,j3,doublepow] at h
  change (4:R)^n*S≤(J.f (n:Rat)+3)^(2*n) at h
  have hn:J.f (n:Rat)+3≤r:=by
    dsimp only [n];rw [Rat.natCast_add,J.plus,Rat.natCast_ofNat,J.one];grind
  have n0:0≤J.f (n:Rat):=J.nn _ Rat.natCast_nonneg
  have bounded:=Std.le_trans h (pmono (J.f (n:Rat)+3) r (by grind) hn (2*n))
  have e:=physical_majorant J L B shift r hr coord wr m k hk
  change B.norm (A m 1-A k 1)≤S*t^(2*m+3) at e
  rw [show 2*m+3=2*n+1 by dsimp [n];omega] at e
  have pr:=Preorder.le_of_lt hr
  have pt:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr)
  have w:=OrderedRing.mul_nonneg (pp (4:R) (by grind) n) pr
  have u:=OrderedRing.mul_le_mul_of_nonneg_left e w
  have v:=OrderedRing.mul_le_mul_of_nonneg_right bounded
    (OrderedRing.mul_nonneg pr (pp t pt (2*n+1)))
  have unit: r^(2*n)*(r*t^(2*n+1))=1:=by
    rw [Semiring.pow_succ]
    have z:=pow_unit r hr (2*n)
    have one:=Field.mul_inv_cancel (Preorder.ne_of_gt hr)
    change r^(2*n)*(r*((r⁻¹)^(2*n)*r⁻¹))=1
    calc
      _ = (r^(2*n)*(r⁻¹)^(2*n))*(r*r⁻¹) := by grind
      _ = _ := by rw [z,one,Semiring.mul_one]
  rw [unit] at v
  change 4^n*r*B.norm (A m 1-A k 1)≤1
  grind
#print axioms exponential
end LQG.Canonical.ConeHP
