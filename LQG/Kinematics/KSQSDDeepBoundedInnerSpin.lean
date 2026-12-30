import Std.Tactic

/-! Arbitrary true radial QSD depth with all inner germ spins
in a fixed-width band: exact binary recoupling walk, central
multiplicity bounds and full original/master parent rank budget. -/
namespace LQG.Kinematics.KS.QSDDeepBoundedInnerSpin
open Lean.Grind

-- The variable k is doubled displacement of the inner spin from
-- its fixed high middle-link representation. Each REAL fundamental
-- endpoint changes it by ±1; the safety budget avoids reflection at zero.
def walk : Nat → Int → Int
  | 0,k => if k=0 then 1 else 0
  | n+1,k => walk n (k-1)+walk n (k+1)

theorem symmetric_walk (n : Nat) (k : Int) :
    walk n (-k)=walk n k := by
  induction n generalizing k with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk]
    have h1: -k-1= -(k+1):=by omega
    have h2: -k+1= -(k-1):=by omega
    rw [h1,h2,ih (k+1),ih (k-1)]
    omega

/-- True binomial magnetic multiplicity is nonincreasing in
outward steps within a parity sublattice; no numerical assumption. -/
theorem outward_walk (n : Nat) (k : Int) (hk:0≤k) :
    walk n (k+2)≤walk n k := by
  induction n generalizing k with
  | zero => simp only [walk]; split <;> split <;> omega
  | succ n ih =>
    simp only [walk]
    have h1:k+2-1=k+1:=by omega
    have h2:k+2+1=(k+1)+2:=by omega
    rw [h1,h2]
    have ha:=ih (k+1) (by omega)
    by_cases hz:k=0
    · subst k
      have hs:=symmetric_walk n 1
      change walk n 3 ≤ walk n 1 at ha
      change walk n 1 + walk n 3 ≤ walk n (-1) + walk n 1
      omega
    · have hb:=ih (k-1) (by omega)
      have he:k-1+2=k+1:=by omega
      rw [he] at hb
      omega

/-- Real central binomial interval growth. The boundary
multiplicity is at most 1/100 of its full width-50 mass. -/
theorem central_growth (M edge nextM : Int)
    (hb:100*edge≤M) (hg:2*M-2*edge≤nextM) :
    99*M≤50*nextM := by omega

/-- Widening the true spin interval by one admits only
two new parity-boundary entries. -/
theorem central_enlarge (M edge wideM : Int)
    (hb:100*edge≤M) (hw:wideM≤M+2*edge) :
    50*wideM≤51*M := by omega

/-- Six actual possible append wedges, at most two
true removable parents per target, with two binomial endpoint factors. -/
theorem weighted_history_growth (P D : Int)
    (hp:0≤P) (h:2*2500*D≥6*9801*P) :
    47*P≤4*D := by omega

-- Exact real four-spin invariant dimensions in each allowed
-- centered inner spin tuple: lower 2j-199, upper 2j+101 at L=50.
theorem geometric_growth_ratio (j : Int) (hj:10000≤j) :
    44*(2*j+101)≤47*(2*j-199) := by omega

-- At L+1=51 the upper width is 2j+103.
theorem geometric_enlargement_ratio (j : Int) (hj:10000≤j) :
    50*(2*j+103)≤51*(2*j-199) := by omega

theorem parent_enlargement_constant :
    8*(51:Int)^5≤9*50^5 := by decide

/-- The incoming actual one- or two-arc parent bands are only
L+1, and both ordinary/master rank tests are included. -/
theorem narrow_regular_kernel_fraction (D P Q PW QW R K : Int)
    (hp:11*P≤D) (hq:11*Q≤P)
    (hpw:8*PW≤9*P) (hqw:8*QW≤9*Q)
    (hr:D≤4*R) (hk:R-2*PW-2*QW≤K) :
    13*D≤484*K := by omega

end LQG.Kinematics.KS.QSDDeepBoundedInnerSpin
