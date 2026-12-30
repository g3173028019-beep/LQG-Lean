import LQG.Phenomenology.LQCExponentialOriginalGapWindow

/-! All scales and exact *source* weights of the flat LQC scalar
lattice. Counting uses powers of two, so no unjustified numerical
logarithm enters the finite certificate. -/
namespace LQG.Phenomenology.ExponentialDyadicPhysicalWeights
open Lean.Grind
open LQG.Phenomenology.ExponentialVolumeLinkHardy
open LQG.Phenomenology.ExponentialOriginalGapWindow

def mass (n : Nat) : Rat := (n:Rat)⁻¹
def link (n : Nat) : Rat := (n:Rat)+1/2
def resist (n : Nat) : Rat := (link n)⁻¹

theorem link_pos (n : Nat) : 0<link n := by
  have hh := Rat.natCast_nonneg (a:=n)
  unfold link; grind

theorem exact_inverse (n : Nat) : resist n*link n=1 :=
  Rat.inv_mul_cancel _ (by have := link_pos n; grind)

theorem mass_nonnegative (n : Nat) : 0≤mass n := by
  cases n with
  | zero => simp [mass]
  | succ n =>
    have h := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_succ n))
    unfold mass; grind

theorem resist_positive (n : Nat) : 0<resist n := Rat.inv_pos.mpr (link_pos n)

private theorem inv_order (x y : Rat) (px : 0<x) (xy : x≤y) : y⁻¹≤x⁻¹ := by
  have py : 0<y := by grind
  have invx := Rat.mul_inv_cancel x (by grind)
  have invy := Rat.mul_inv_cancel y (by grind)
  apply Rat.le_of_mul_le_mul_left (c:=x*y) _ (Rat.mul_pos px py)
  calc
    (x*y)*y⁻¹ = x*(y*y⁻¹) := by grind
    _ = x := by rw [invy]; grind
    _ ≤ y := xy
    _ = y*(x*x⁻¹) := by rw [invx]; grind
    _ = (x*y)*x⁻¹ := by grind

theorem resist_le_mass (n : Nat) (nonzero : 0<n) : resist n≤mass n :=
  inv_order _ _ (Rat.natCast_pos.mpr nonzero) (by unfold link; grind)

theorem sum_split (f : Nat → Rat) (n m k : Nat) :
    sumSites f n (m+k)=sumSites f n m+sumSites f (n+m) k := by
  induction m generalizing n with
  | zero => simp [sumSites] <;> grind
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [sumSites]
    rw [ih]
    have ix : n+1+m=n+(m+1) := by omega
    rw [ix]
    grind

theorem sum_bounds (f : Nat → Rat) (n m : Nat) (lo hi : Rat)
    (h : ∀ i, n≤i → i<n+m → lo≤f i ∧ f i≤hi) :
    (m:Rat)*lo≤sumSites f n m ∧ sumSites f n m≤(m:Rat)*hi := by
  induction m generalizing n with
  | zero => simp [sumSites] <;> grind
  | succ m ih =>
    have start := h n (by omega) (by omega)
    have tail := ih (n+1) (by intro i hn hm; exact h i (by omega) (by omega))
    simp only [sumSites]
    have cast : (↑(m+1):Rat)=(m:Rat)+1 := by rw [Rat.natCast_add]; rfl
    rw [cast]
    grind

/-- Any actual dyadic band [M,2M) carries weight between 1/2 and
1 for b_n=1/n; not an integral approximation or fitted exponent. -/
theorem dyadic_band (M : Nat) (hM : 0<M) :
    1/2≤sumSites mass M M ∧ sumSites mass M M≤1 := by
  have mp := Rat.natCast_pos.mpr hM
  have pp : 0<(2:Rat)*(M:Rat) := by grind
  have inv1 := Rat.mul_inv_cancel (M:Rat) (by grind)
  have inv2 := Rat.mul_inv_cancel (2*(M:Rat)) (by grind)
  have bounds := sum_bounds mass M M (2*(M:Rat))⁻¹ (M:Rat)⁻¹ (by
    intro i hi hend
    have h1 := Rat.natCast_le_natCast.mpr hi
    have h2 := Rat.natCast_lt_natCast.mpr hend
    rw [Rat.natCast_add] at h2
    have ip : 0<(i:Rat) := by grind
    exact ⟨inv_order _ _ ip (by grind),inv_order _ _ mp h1⟩)
  grind

/-- Exact harmonic upper bound of logarithmic order k for the full
set of sites from 1 to 2^k−1, including the physical n=1 end. -/
theorem prefix_log (k : Nat) : sumSites mass 1 (2^k-1)≤(k:Rat) := by
  induction k with
  | zero => decide +kernel
  | succ p ih =>
    have pos : 0<2^p := Nat.pow_pos (show 0<(2:Nat) by decide)
    have b := (dyadic_band (2^p) pos).2
    have step : 2^(p+1)-1=(2^p-1)+2^p := by rw [Nat.pow_succ]; omega
    have first : 1+(2^p-1)=2^p := by omega
    rw [step,sum_split,first]
    have cast : (↑(p+1):Rat)=(p:Rat)+1 := by rw [Rat.natCast_add]; rfl
    rw [cast]
    grind

/-- Literal source coefficients in the previously generic interval
theorem, for any pair of rational arrays and arbitrary integer range. -/
theorem literal_source_window (X Y : Nat → Rat) (n m : Nat) :
    sumSites (fun i => mass i*norm2 (X i) (Y i)) n m ≤
      2*sumSites mass n m*
       (norm2 (X (n+m)) (Y (n+m))+
         dist (chain link resist X Y n m)*energy (chain link resist X Y n m)) :=
  weighted_window link resist mass X Y n m (by intro k; have := link_pos k; grind)
    (by intro k; have := resist_positive k; grind) mass_nonnegative exact_inverse

end LQG.Phenomenology.ExponentialDyadicPhysicalWeights
