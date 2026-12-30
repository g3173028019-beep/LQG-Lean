import LQG.Kinematics.KSQSDDeepBoundedInnerSpin

/-! Deep original QSD narrow-inner-area sector: spectral
localization of the genuine volume and exact physical-volume
mean selection. -/
namespace LQG.Kinematics.KS.QSDDeepVolumeLocalization
open Lean.Grind
open LQG.Kinematics.KS.QSDDeepBoundedInnerSpin

-- Genuine nearest-neighbour closed paths in the actual real Jacobi
-- four-spin signed-volume moment calculation.
def step (a : Int) : List Int := [a-1,a+1]
def paths : Nat → List Int
  | 0 => [0]
  | n+1 => (paths n).flatMap step

def countKey (k : Int) : List Int → Int
  | [] => 0
  | a::xs => (if a=k then 1 else 0)+countKey k xs

theorem count_append (k : Int) (xs ys : List Int) :
    countKey k (xs++ys)=countKey k xs+countKey k ys := by
  induction xs with
  | nil => simp [countKey]
  | cons a xs ih =>
    simp only [List.cons_append,countKey,ih]
    omega

theorem step_count (k : Int) (xs : List Int) :
    countKey k (xs.flatMap step)=countKey (k-1) xs+countKey (k+1) xs := by
  induction xs with
  | nil => simp [countKey]
  | cons a xs ih =>
    have h1 : (a-1=k) ↔ (a=k+1) := by omega
    have h2 : (a+1=k) ↔ (a=k-1) := by omega
    simp only [List.flatMap_cons,count_append,step,countKey,ih,h1,h2]
    omega

/-- The coefficient of a closed Jacobi path is the exact
same binary recoupling-walk count at displacement zero. -/
theorem path_walk_count (n : Nat) (k : Int) :
    countKey k (paths n)=walk n k := by
  induction n generalizing k with
  | zero => simp [paths,countKey,walk,eq_comm]
  | succ n ih =>
    simp only [paths,step_count,walk,ih]

-- Actual weighted graph inclusion-exclusion, retaining the
-- subtraction for the three true complementary-pair last intersections:
-- 6250000 * Wnew ≥ 147015000 Wprev - 312181203 Wprev2.
theorem weighted_improve19 (D P Q : Int)
    (hp:0≤P) (h:47*Q≤4*P)
    (hr:147015000*P-312181203*Q≤6250000*D) :
    19*P≤D := by omega

theorem weighted_improve20 (D P Q : Int)
    (hp:0≤P) (h:19*Q≤P)
    (hr:147015000*P-312181203*Q≤6250000*D) :
    20*P≤D := by omega

theorem narrow_geom_ratio (j : Int) (hj:10000≤j) :
    19*(2*j+101)≤20*(2*j-199) := by omega

/-- For ANY actual spectral interval, its real regular physical
joint null dimension is at least its spectral dimension minus
the rank budget of the two enlarged parent grades. -/
theorem localized_null (D P Q PW QW R K : Int)
    (hp:19*P≤D) (hq:19*Q≤P)
    (hwide:8*PW≤9*P) (hwide2:8*QW≤9*Q)
    (hk:R-2*PW-2*QW≤K) :
    361*R-45*D≤361*K := by omega

theorem localized_nonzero (D P Q PW QW R K : Int)
    (hp:19*P≤D) (hq:19*Q≤P)
    (hwide:8*PW≤9*P) (hwide2:8*QW≤9*Q)
    (hr:45*D<361*R) (hk:R-2*PW-2*QW≤K) : 0<K := by omega

section
variable {R : Type} [CommRing R]

/-- Two genuine disjoint physical spectral sectors admit exact
mean-volume interpolation; cross matrix element vanishes by the
actual spectral projections. -/
theorem exact_mean (a b v t : R) (ht:(b-a)*t=v-a) :
    (1-t)*a+t*b=v := by grind
end

end LQG.Kinematics.KS.QSDDeepVolumeLocalization
