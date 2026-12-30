import LQG.Geometry.TwoBundleFluxNoise
/-! Newton factors at the actual partial-flux spectral levels. The
saturated falling factorials are handled at zero and beyond the available
number of slots; no division by counts that may vanish. -/
namespace LQG.Geometry.DipoleFallingIdentities
open Lean.Grind
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.CutSingletPolynomial
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

theorem beyond (x k:Nat) (h:x<k) : fall x k=0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases x with
    | zero => simp [fall]
    | succ x => simp [fall,ih x (by omega)]

theorem end_factor (x k:Nat) : fall x (k+1)=fall x k*((x:Int)-(k:Int)) := by
  induction k generalizing x with
  | zero => simp [fall]
  | succ k ih =>
    cases x with
    | zero => simp [fall]
    | succ x =>
      have hk:=ih x
      simp only [fall,Nat.succ_sub_one] at *;grind

theorem erase_factor (x k:Nat) : (x:Int)*fall (x-1) k=((x:Int)-(k:Int))*fall x k := by
  have h:=end_factor x k
  rw [fall] at h;grind

/-- Includes all k, not just k≤q. The first falling factor vanishes
when the Newton degree exceeds the spectral label q. -/
theorem newton_at_level (m q k:Nat) (hq:q+q≤m) :
    spectralPoly m (level q m:R) k=(fall q k:R)*(fall (m+1-q) k:R) := by
  induction k with
  | zero => simp [spectralPoly,fall];grind
  | succ k ih =>
    have h:(m+1-q)+q=m+1:=by omega
    have hh:=congrArg (fun (z:Nat)=>(z:R)) h
    simp only [Semiring.natCast_add] at hh
    rw [spectralPoly,ih,end_factor,end_factor];unfold level;grind
#print axioms newton_at_level
end LQG.Geometry.DipoleFallingIdentities
