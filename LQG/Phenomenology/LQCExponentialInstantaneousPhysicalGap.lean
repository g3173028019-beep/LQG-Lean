import LQG.Phenomenology.LQCExponentialDyadicPhysicalWeights

/-! Direct finite-form gap for the original half-line weights, every
dyadic wall location and any finite support large enough to contain
the anchor band. Only the fixed positive multiple 12πG is normalized
out of the geometric link form. -/
namespace LQG.Phenomenology.ExponentialInstantaneousPhysicalGap
open Lean.Grind
open LQG.Phenomenology.ExponentialVolumeLinkHardy
open LQG.Phenomenology.ExponentialOriginalGapWindow
open LQG.Phenomenology.ExponentialDyadicPhysicalWeights

private theorem value_pos (x y : Rat) : 0≤norm2 x y := by
  have h := OrderedRing.sq_nonneg (a:=x)
  have g := OrderedRing.sq_nonneg (a:=y)
  unfold norm2
  grind

private theorem pointwise_sum (f g : Nat → Rat) (n m : Nat)
    (h : ∀i,n≤i → i<n+m → f i≤g i) : sumSites f n m≤sumSites g n m := by
  induction m generalizing n with
  | zero => simp [sumSites]
  | succ m ih =>
    have start := h n (by omega) (by omega)
    have tail := ih (n+1) (by intro i hi hj; exact h i (by omega) (by omega))
    simp only [sumSites]; grind

private theorem part_le (f : Nat → Rat) (n m L : Nat) (hn : 1≤n)
    (hL : n+m≤1+L) (hf : ∀i,0≤f i) : sumSites f n m≤sumSites f 1 L := by
  let a := n-1
  let b := L-(a+m)
  have ha : 1+a=n := by dsimp [a]; omega
  have total : L=a+(m+b) := by dsimp [a,b]; omega
  have left := sumSites_nonneg f 1 a hf
  have right := sumSites_nonneg f (n+m) b hf
  rw [total,sum_split,ha,sum_split]
  grind

private theorem sum_to_list (f : Nat → Rat) (n m : Nat) :
    sumSites f n m=((List.range' n m).map f).sum := by
  induction m generalizing n with
  | zero => simp [sumSites]
  | succ k ih => simp only [sumSites,List.range'_succ,List.map_cons,List.sum_cons,ih]

def square (X Y : Nat → Rat) (n : Nat) := norm2 (X n) (Y n)
def site (X Y : Nat → Rat) (n : Nat) := mass n*square X Y n
def geo (X Y : Nat → Rat) (n : Nat) :=
  link n*norm2 (X (n+1)-X n) (Y (n+1)-Y n)
def wall (P X Y : Nat → Rat) (n : Nat) := P n*site X Y n

private theorem chain_totals (X Y : Nat → Rat) (n m : Nat) :
    dist (chain link resist X Y n m)=sumSites resist n m ∧
    energy (chain link resist X Y n m)=sumSites (geo X Y) n m := by
  induction m generalizing n with
  | zero => simp [chain,dist,energy,sumSites]
  | succ k ih =>
    have t := ih (n+1)
    simp only [chain,dist,energy,sumSites,geo,t.1,t.2]
    trivial

private theorem combine_bound (low massBound anchor R E K G P : Rat)
    (hm0 : 0≤massBound) (ha0 : 0≤anchor) (hr0 : 0≤R) (he0 : 0≤E)
    (hK : massBound≤K) (hR : R≤K) (hE : E≤G) (ha : anchor≤2*P)
    (base : low≤2*massBound*(anchor+R*E)) :
    low≤4*K*P+2*K^2*G := by
  have gra : 0≤G := by grind
  have kr : 0≤K := by grind
  have t1 := Rat.mul_le_mul_of_nonneg_left hE hr0
  have t2 := Rat.mul_le_mul_of_nonneg_right hR gra
  have posg := Rat.mul_nonneg hr0 he0
  have first := Rat.mul_le_mul_of_nonneg_right hK (show 0≤anchor+R*E by grind)
  have second := Rat.mul_le_mul_of_nonneg_left (show anchor+R*E≤2*P+K*G by grind) kr
  grind

/-- If the actual diagonal wall is at least one in the physical
band n≥2^k, then, on every permitted support, the geometric gap
inverse is O((k+1)^2). All constants are explicit; P below can be
the true exponential q exp(2aφ)n² or any stronger positive wall. -/
theorem physical_gap (k L : Nat) (P X Y : Nat → Rat)
    (size : 2*(2^k)≤L+1) (Ppos : ∀n,0≤P n) (tail : ∀n,2^k≤n → 1≤P n) :
    sumSites (site X Y) 1 L ≤
      (4*((k:Rat)+1)+1)*sumSites (wall P X Y) 1 L+
      2*((k:Rat)+1)^2*sumSites (geo X Y) 1 L := by
  let M := 2^k
  have Mpos : 0<M := Nat.pow_pos (show 0<(2:Nat) by decide)
  have sf : ∀n,0≤site X Y n := fun n =>
    Rat.mul_nonneg (mass_nonnegative n) (value_pos _ _)
  have gf : ∀n,0≤geo X Y n := fun n =>
    Rat.mul_nonneg (by have := link_pos n; grind) (value_pos _ _)
  have pf : ∀n,0≤wall P X Y n := fun n => Rat.mul_nonneg (Ppos n) (sf n)
  have dom : ∀n,M≤n → site X Y n≤wall P X Y n := by
    intro n hn
    have w := Rat.mul_le_mul_of_nonneg_right (tail _ hn) (sf n)
    unfold wall; grind
  have band : sumSites (site X Y) M M≤sumSites (wall P X Y) 1 L := by
    calc
      _ ≤ sumSites (wall P X Y) M M := pointwise_sum _ _ _ _ (by
        intro n hn hlt; exact dom n hn)
      _ ≤ _ := part_le _ _ _ _ (by omega) (by dsimp [M] at *; omega) pf
  have nonempty : List.range' M M≠[] := by simp; omega
  obtain ⟨j,hj,hsmall⟩ := exists_outer_anchor (square X Y) mass
    (List.range' M M) nonempty mass_nonnegative
  rw [←sum_to_list,←sum_to_list] at hsmall
  change sumSites mass M M*square X Y j≤sumSites (site X Y) M M at hsmall
  have jinn := List.mem_range'_1.mp hj
  have bM := (dyadic_band M Mpos).1
  have anchorCombined := Rat.mul_le_mul_of_nonneg_right bM
    (value_pos (X j) (Y j))
  have anch : square X Y j≤2*sumSites (wall P X Y) 1 L := by
    change (1/2:Rat)*square X Y j≤sumSites mass M M*square X Y j at anchorCombined
    grind
  let m := j-1
  have stop : 1+m=j := by dsimp [m]; omega
  have all : 1+m≤1+L := by dsimp [M,m] at *; omega
  have indices : m≤2^(k+1)-1 := by rw [Nat.pow_succ]; dsimp [m,M] at *; omega
  have kmass : sumSites mass 1 m≤(k:Rat)+1 := by
    have h0 := part_le mass 1 m (2^(k+1)-1) (by omega) (by omega) mass_nonnegative
    have h1 := prefix_log (k+1)
    rw [Rat.natCast_add] at h1
    grind
  have dmass : sumSites resist 1 m≤sumSites mass 1 m := by
    apply pointwise_sum; intro i h1 h2; exact resist_le_mass i (by omega)
  have genergy := part_le (geo X Y) 1 m L (by omega) all gf
  have literal := literal_source_window X Y 1 m
  have links := chain_totals X Y 1 m
  rw [links.1,links.2,stop] at literal
  change sumSites (site X Y) 1 m≤2*sumSites mass 1 m*
    (square X Y j+sumSites resist 1 m*sumSites (geo X Y) 1 m) at literal
  have low := combine_bound _ _ _ _ _ ((k:Rat)+1) _ _
    (sumSites_nonneg mass 1 m mass_nonnegative) (value_pos (X j) (Y j))
    (sumSites_nonneg resist 1 m (by intro i; have := resist_positive i; grind))
    (sumSites_nonneg (geo X Y) 1 m gf) kmass (by grind) genergy anch literal
  have restSize : m≤L := by omega
  have rest : sumSites (site X Y) (1+m) (L-m)≤sumSites (wall P X Y) 1 L := by
    calc
      _ ≤ sumSites (wall P X Y) (1+m) (L-m) := pointwise_sum _ _ _ _ (by
        intro i h1 h2; exact dom i (by omega))
      _ ≤ _ := part_le _ _ _ _ (by omega) (by omega) pf
  have total := sum_split (site X Y) 1 m (L-m)
  have hl : m+(L-m)=L := by omega
  rw [hl] at total
  grind

end LQG.Phenomenology.ExponentialInstantaneousPhysicalGap
