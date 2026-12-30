import LQG.SpinFoam.MelonNonstationaryIBPAlgebra
import LQG.SpinFoam.MelonPhaseFourierCount

/-! Explicit convergent shell/tail estimate after nonstationary phase
integration along a largest chart frequency. There are at most six
unbounded chart coordinates and exactly eighteen physical dimension
powers, so 26 ordinary phase derivatives suffice with two summable
powers left over even using the crude full-box shell count. All
bounds are kernel-checked ordered-field algebra; a physical Abel
limit still requires the local oscillatory and measure attachment. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
variable {S : Type} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S]
  [OrderedRing S]
attribute [local instance] Semiring.natCast

theorem nat_cast_nonnegative (n : Nat) : 0≤(n:S) := by
  simpa only [Semiring.natCast_zero] using
    (OrderedRing.natCast_le_natCast_of_le (R:=S) 0 n (Nat.zero_le _))

theorem nat_cast_positive (n : Nat) (h:0<n) : 0<(n:S) := by
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [hm,Semiring.natCast_succ]
  have M:=nat_cast_nonnegative (S:=S) m
  have O:=OrderedRing.zero_lt_one (R:=S)
  grind

theorem division_pow_reduce (x a : S) (hx:0<x) (k l : Nat) :
    (a/x^(k+l))*x^k=a/x^l := by
  rw [Semiring.pow_add]
  have P:=pow_positive x hx k
  have Q:=pow_positive x hx l
  have pn:x^k≠0 := fun E=>by rw [E] at P;grind
  have qn:x^l≠0 := fun E=>by rw [E] at Q;grind
  grind

theorem weighted_mode_26 (V W C x : S) (hx:0<x) (hV:0≤V) (hW:0≤W) (hC:0≤C)
    (vbound:V≤C/x^26) (wbound:W≤(4*x)^18) :
    W*V≤(4:S)^18*C/x^8 := by
  have P0:0≤(4:S) := by have O:=OrderedRing.zero_lt_one (R:=S);grind
  have x0:0≤x := Preorder.le_of_lt hx
  have K:=pow_nonnegative (4*x) (OrderedRing.mul_nonneg P0 x0) 18
  have A:=OrderedRing.mul_le_mul_of_nonneg_right wbound hV
  have B:=OrderedRing.mul_le_mul_of_nonneg_left vbound K
  have E:(4*x)^18*(C/x^26)=(4:S)^18*C/x^8 := by
    rw [CommSemiring.mul_pow]
    have H:=division_pow_reduce x C hx 18 8
    change (C/x^26)*x^18=C/x^8 at H
    grind
  rw [E] at B
  exact IsPreorder.le_trans _ _ _ A B

/-- Each max shell contributes at most C4^18/(M+1)^2. Use the
checked integer box cardinality and physical cubic dimensions;
no approximation in the homogeneous label norm is needed. -/
theorem phase_shell_26 (M count weight : Nat) (V C : S)
    (hV:0≤V) (hC:0≤C)
    (hc:count≤(M+1)^6) (hw:weight≤(4*(M+1))^18)
    (h:V≤C/((M+1:Nat):S)^26) :
    (count:S)*(weight:S)*V≤(4:S)^18*C/((M+1:Nat):S)^2 := by
  let x:=((M+1:Nat):S)
  have x0:0<x := nat_cast_positive _ (by omega)
  have weight0:0≤(weight:S) := nat_cast_nonnegative _
  have count0:0≤(count:S) := nat_cast_nonnegative _
  have W := OrderedRing.natCast_le_natCast_of_le (R:=S) weight ((4*(M+1))^18) hw
  rw [Semiring.natCast_pow,Semiring.natCast_mul] at W
  have W' : (weight:S)≤(4*x)^18 := by
    have four : ((4:Nat):S)=(4:S) := (Semiring.ofNat_eq_natCast 4).symm
    rw [four] at W
    exact W
  have A:=weighted_mode_26 V (weight:S) C x x0 hV weight0 hC h W'
  have N:=OrderedRing.natCast_le_natCast_of_le (R:=S) count ((M+1)^6) hc
  rw [Semiring.natCast_pow] at N
  have N' : (count:S)≤x^6 := N
  have P:=OrderedRing.mul_nonneg weight0 hV
  have Q:=OrderedRing.mul_le_mul_of_nonneg_right N' P
  have T:=OrderedRing.mul_le_mul_of_nonneg_left A (pow_nonnegative x (Preorder.le_of_lt x0) 6)
  have H:=division_pow_reduce x ((4:S)^18*C) x0 6 2
  change (((4:S)^18*C)/x^8)*x^6=((4:S)^18*C)/x^2 at H
  calc
    _ = (count:S)*((weight:S)*V) := by grind
    _ ≤ x^6*((weight:S)*V) := Q
    _ ≤ x^6*((4:S)^18*C/x^8) := T
    _ = _ := by grind

theorem liouville_tail_step (x : S) (hx:0<x) :
    1/(x+1)^2≤1/x-1/(x+1) := by
  have O:=OrderedRing.zero_lt_one (R:=S)
  have P:0<x+1 := by grind
  have X:x≠0 := fun E=>by rw [E] at hx;grind
  have Y:x+1≠0 := fun E=>by rw [E] at P;grind
  have T:0<(x+1)^2 := pow_positive _ P 2
  have E:(1/x-1/(x+1))*(x+1)^2=1+1/x := by grind
  have J := Field.IsOrdered.inv_pos_iff.mpr hx
  have H:1≤(1/x-1/(x+1))*(x+1)^2 := by
    rw [E,Field.div_eq_mul_inv,Semiring.one_mul]
    grind
  have Tinv := Field.IsOrdered.inv_pos_iff.mpr T
  have Q:=OrderedRing.mul_le_mul_of_nonneg_right H (Preorder.le_of_lt Tinv)
  have Tn:(x+1)^2≠0 := fun H=>by rw [H] at T;grind
  rw [Field.div_eq_mul_inv]
  grind

def inverse_square_tail (N : Nat) : Nat→S
  | 0=>0
  | L+1=>1/((N+1:Nat):S)^2+inverse_square_tail (N+1) L

theorem inverse_square_tail_telescopes (N L : Nat) (hN:0<N) :
    (inverse_square_tail N L:S)≤1/(N:S)-1/((N+L:Nat):S) := by
  induction L generalizing N with
  | zero => simp only [inverse_square_tail,Nat.add_zero];grind
  | succ L ih =>
    rw [inverse_square_tail]
    have A:=liouville_tail_step (N:S) (nat_cast_positive N hN)
    rw [←Semiring.natCast_succ] at A
    have B:=ih (N+1) (by omega)
    have E:N+1+L=N+(L+1) := by omega
    rw [E] at B
    grind

theorem inverse_square_tail_bound (N L : Nat) (hN:0<N) :
    (inverse_square_tail N L:S)≤1/(N:S) := by
  have H:=inverse_square_tail_telescopes (S:=S) N L hN
  have P:=nat_cast_positive (S:=S) (N+L) (by omega)
  have Q:=Field.IsOrdered.inv_pos_iff.mpr P
  rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.div_eq_mul_inv,Semiring.one_mul] at H
  rw [Field.div_eq_mul_inv,Semiring.one_mul]
  grind

#print axioms weighted_mode_26
#print axioms phase_shell_26
#print axioms inverse_square_tail_telescopes
#print axioms inverse_square_tail_bound
end LQG.SpinFoam.DampedDerivative
