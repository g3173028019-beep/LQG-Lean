import LQG.Phenomenology.LQCExponentialExactInstantaneousSpectrum
import LQG.Phenomenology.LQCExponentialDyadicPhysicalWeights

/-! Arbitrary-volume, true original commutator with a finite
fractional-resolution detector. Its order drops from n² to n when
the detector varies at most O(1/n) from one volume to the next. -/
namespace LQG.Phenomenology.ExponentialLogVolumeDetector
open Lean.Grind
open LQG.Phenomenology.ExponentialExactInstantaneousSpectrum
open LQG.Phenomenology.ExponentialDyadicPhysicalWeights

def msum (f : Nat→Rat) : Nat→Rat
  | 0 => 0
  | k+1 => msum f k+f (k+1)
def magnitude (X Y : Nat→Rat) (n : Nat) := (X n)^2+(Y n)^2

def upper (m : Nat→Rat) (n : Nat) := ((n:Rat)+1/2)*(m n-m (n+1))
def lower (m : Nat→Rat) (n : Nat) := ((n:Rat)-1/2)*(m n-m (n-1))
def cform (m U : Nat→Rat) (n : Nat) := upper m n*U (n+1)+lower m n*U (n-1)

theorem physical_commutator (m U : Nat→Rat) (g δ : Rat) (n : Nat) :
    m n*originalRow g δ U n-originalRow g δ (fun k=>m k*U k) n =
      -g*(n:Rat)*cform m U n := by
  unfold originalRow cform upper lower; grind

private theorem mag_nonneg (X Y : Nat→Rat) (n : Nat) : 0≤magnitude X Y n := by
  have r := OrderedRing.sq_nonneg (a:=X n); have b := OrderedRing.sq_nonneg (a:=Y n)
  unfold magnitude; grind

private theorem inverse_shift (n : Nat) (hn : 0<n) :
    mass (n+1)≤mass n ∧ mass n≤2*mass (n+1) := by
  have nx := Rat.natCast_pos.mpr hn
  have n1 : (↑(n+1):Rat)=(n:Rat)+1 := by rw [Rat.natCast_add]; rfl
  have p : 0<(n:Rat)+1 := by grind
  have up := Rat.inv_pos.mpr nx; have vp := Rat.inv_pos.mpr p
  have au := Rat.mul_inv_cancel (n:Rat) (by grind)
  have bv := Rat.mul_inv_cancel ((n:Rat)+1) (by grind)
  have one : (1:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  have eq1 : (n:Rat)*((n:Rat)+1)*((n:Rat)+1)⁻¹=(n:Rat) := by calc
    _=(n:Rat)*(((n:Rat)+1)*((n:Rat)+1)⁻¹) := by grind
    _=_ := by rw [bv]; grind
  have eq2 : (n:Rat)*((n:Rat)+1)*(n:Rat)⁻¹=(n:Rat)+1 := by calc
    _=((n:Rat)+1)*((n:Rat)*(n:Rat)⁻¹) := by grind
    _=_ := by rw [au]; grind
  unfold mass; rw [n1]
  constructor
  · apply Rat.le_of_mul_le_mul_left (c:=(n:Rat)*((n:Rat)+1)) _ (Rat.mul_pos nx p)
    grind
  · apply Rat.le_of_mul_le_mul_left (c:=(n:Rat)*((n:Rat)+1)) _ (Rat.mul_pos nx p)
    grind

theorem shift_up (q : Nat→Rat) (qp : ∀n,0≤q n) (k : Nat) :
    msum (fun n=>mass n*q (n+1)) k≤2*msum (fun n=>mass n*q n) (k+1) := by
  induction k with
  | zero =>
    simp only [msum]
    have h := Rat.mul_nonneg (mass_nonnegative 1) (qp 1)
    grind
  | succ k ih =>
    have localBound := Rat.mul_le_mul_of_nonneg_right
       (inverse_shift (k+1) (by omega)).2 (qp (k+2))
    change msum (fun n=>mass n*q (n+1)) k+mass (k+1)*q (k+2)≤
      2*(msum (fun n=>mass n*q n) (k+1)+mass (k+2)*q (k+2))
    grind

theorem shift_down (q : Nat→Rat) (q0 : q 0=0) (qp : ∀n,0≤q n) (k : Nat) :
    msum (fun n=>mass n*q (n-1)) (k+1)≤msum (fun n=>mass n*q n) k := by
  induction k with
  | zero => simp [msum,q0] <;> grind
  | succ k ih =>
    have localBound := Rat.mul_le_mul_of_nonneg_right
       (inverse_shift (k+1) (by omega)).1 (qp (k+1))
    have sub : k+2-1=k+1 := by omega
    change msum (fun n=>mass n*q (n-1)) (k+1)+mass (k+2)*q (k+2-1)≤
      msum (fun n=>mass n*q n) k+mass (k+1)*q (k+1)
    rw [sub]; grind

theorem pairing_square (a b L x y : Rat) (ha : a^2≤L^2) (hb : b^2≤L^2) :
    (a*x+b*y)^2≤2*L^2*(x^2+y^2) := by
  have s := OrderedRing.sq_nonneg (a:=a*x-b*y)
  have f := Rat.mul_le_mul_of_nonneg_right ha (OrderedRing.sq_nonneg (a:=x))
  have g := Rat.mul_le_mul_of_nonneg_right hb (OrderedRing.sq_nonneg (a:=y))
  grind

theorem summed_links (m X Y : Nat→Rat) (L : Rat) (k : Nat)
    (hu : ∀n,0<n → (upper m n)^2≤L^2) (hl : ∀n,0<n → (lower m n)^2≤L^2) :
    msum (fun n=>mass n*magnitude (cform m X) (cform m Y) n) k ≤
    2*L^2*(msum (fun n=>mass n*magnitude X Y (n+1)) k+
           msum (fun n=>mass n*magnitude X Y (n-1)) k) := by
  induction k with
  | zero => simp [msum] <;> grind
  | succ k ih =>
    let n := k+1
    have x := pairing_square _ _ L (X (n+1)) (X (n-1)) (hu n (by dsimp [n]; omega)) (hl n (by dsimp [n]; omega))
    have y := pairing_square _ _ L (Y (n+1)) (Y (n-1)) (hu n (by dsimp [n]; omega)) (hl n (by dsimp [n]; omega))
    have loc : magnitude (cform m X) (cform m Y) n≤2*L^2*(magnitude X Y (n+1)+magnitude X Y (n-1)) := by
      unfold magnitude cform; grind
    have wp := Rat.mul_le_mul_of_nonneg_left loc (mass_nonnegative n)
    change _≤_ at ih
    change msum _ k+mass n*magnitude (cform m X) (cform m Y) n≤_
    simp only [msum]
    dsimp [n] at wp
    grind

private theorem sum_step (q : Nat→Rat) (hp : ∀n,0≤q n) (k : Nat) :
    msum q k≤msum q (k+1) := by have p:=hp (k+1); simp only [msum]; grind

/-- The commutator is bounded from true K to K_-1 with squared
operator norm ≤6 g² L². k is arbitrary, not a fixed truncation. -/
theorem genuine_norm_bound (m X Y : Nat→Rat) (L : Rat) (k : Nat)
    (xz : X 0=0) (yz : Y 0=0)
    (hu : ∀n,0<n → (upper m n)^2≤L^2) (hl : ∀n,0<n → (lower m n)^2≤L^2) :
    msum (fun n=>mass n*magnitude (cform m X) (cform m Y) n) k ≤
       6*L^2*msum (fun n=>mass n*magnitude X Y n) (k+1) := by
  have whole := summed_links m X Y L k hu hl
  have up := shift_up (magnitude X Y) (mag_nonneg X Y) k
  have mp : ∀n,0≤mass n*magnitude X Y n := fun n=>Rat.mul_nonneg (mass_nonnegative n) (mag_nonneg X Y n)
  have zero : magnitude X Y 0=0 := by unfold magnitude; rw [xz,yz]; grind
  have dn : msum (fun n=>mass n*magnitude X Y (n-1)) k≤msum (fun n=>mass n*magnitude X Y n) (k+1) := by
    cases k with
    | zero => simpa only [msum] using (sum_step _ mp 0)
    | succ k =>
      have d := shift_down (magnitude X Y) zero (mag_nonneg X Y) k
      have a := sum_step _ mp k; have b := sum_step _ mp (k+1)
      grind
  have add : msum (fun n=>mass n*magnitude X Y (n+1)) k+
    msum (fun n=>mass n*magnitude X Y (n-1)) k≤3*msum (fun n=>mass n*magnitude X Y n) (k+1) := by grind
  have inc := Rat.mul_le_mul_of_nonneg_left add (show 0≤2*L^2 by have := OrderedRing.sq_nonneg (a:=L); grind)
  grind

end LQG.Phenomenology.ExponentialLogVolumeDetector
