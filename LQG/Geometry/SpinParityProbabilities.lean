import LQG.Geometry.PairedSpectralParity
/-! A basis-independent prediction for a very coarse but physical
angle measurement. Every individual nonzero signed-volume eigenstate
puts exactly half its norm on even and half on odd recoupled spins,
even when the face pairs have very different sizes. -/
namespace LQG.Geometry.SpinParityProbabilities
open Lean.Grind Std LQG.Geometry.PairedSpectralParity LQG.Geometry.VolumeEigenChannel
open LQG.Geometry.VolumeEigenWeights LQG.Geometry.VolumeSpectralPolynomials
open LQG.Geometry.PairedVolumeTrace LQG.Geometry.PairedVolumeSpectralReadout
open LQG.Geometry.HermitianSpinorCriterion
set_option maxHeartbeats 1550000
variable {R:Type} [Field R]
def imbalance (u v:Nat→R) (x:R) : Nat→R
 | 0=>weight u v x 0 | k+1=>imbalance u v x k+(-1:R)^(k+1)*weight u v x (k+1)
def evenMass (u v:Nat→R) (x:R) : Nat→R
 | 0=>weight u v x 0 | k+1=>evenMass u v x k+if (k+1)%2=0 then weight u v x (k+1) else 0
def oddMass (u v:Nat→R) (x:R) : Nat→R
 | 0=>0 | k+1=>oddMass u v x k+if (k+1)%2=1 then weight u v x (k+1) else 0
theorem sign_of_label (k:Nat) : (-1:R)^k=(if k%2=0 then 1 else -1) := by
 induction k with
 | zero=>simp <;> grind
 | succ k ih=>
   rw [Semiring.pow_succ,ih];by_cases h:k%2=0
   · rw [ite_eq_left h,ite_eq_right (by omega:(k+1)%2≠0)];grind
   · rw [ite_eq_right h,ite_eq_left (by omega:(k+1)%2=0)];grind

theorem parity_sums (u v:Nat→R) (x:R) (m:Nat) :
 evenMass u v x m+oddMass u v x m=total u v x m ∧
 evenMass u v x m-oddMass u v x m=imbalance u v x m := by
 induction m with
 | zero=>simp [evenMass,oddMass,total,imbalance] <;> grind
 | succ m ih=>
   simp only [evenMass,oddMass,total,imbalance,sign_of_label]
   by_cases h:(m+1)%2=0
   · rw [ite_eq_left h,ite_eq_right (by omega:(m+1)%2≠1),ite_eq_left h];grind
   · rw [ite_eq_right h,ite_eq_left (by omega:(m+1)%2=1),ite_eq_right h];grind

theorem signedCD (u v:Nat→R) (x:R) (m:Nat)
 (hu:∀k,k<m→u k≠0) (hv:∀k,k<m→v k≠0) :
 bondProd u v m*imbalance u v x m=off (bond u v) x (-x) m := by
 induction m with
 | zero=>simp only [imbalance,off];rw [coordinate _ _ _ _ hu hv];simp [poly] <;> grind
 | succ m ih=>
   have old:=ih (fun k hk=>hu k (by omega)) (fun k hk=>hv k (by omega))
   have st:bondProd u v (m+1)=(u m*v m)*bondProd u v m:=by simp only [bondProd,prodE];grind
   calc _ = (u m*v m)*(bondProd u v m*imbalance u v x m)+(-1:R)^(m+1)*(bondProd u v (m+1)*weight u v x (m+1)) := by rw [imbalance,st];grind
        _ = _ := by rw [old,coordinate _ _ _ _ hu hv];simp only [off,bond,reflection];grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem equal_halves (u v:Nat→R) (x:R) (m:Nat) (hu:∀k,k<m→u k≠0)
 (hv:∀k,k<m→v k≠0) (hx:x≠0) (root:poly (bond u v) x (m+1)=0) :
 2*evenMass u v x m=total u v x m ∧ 2*oddMass u v x m=total u v x m := by
 have z:=CD (bond u v) x (-x) m
 rw [reflection (bond u v) x (m+1),root] at z
 have two:x-(-x)≠0:=by intro h;apply hx;grind
 have orth:off (bond u v) x (-x) m=0:=cancelF _ 0 _ two (by grind)
 have s:=signedCD u v x m hu hv;rw [orth] at s
 have a:=nzprefix u m hu;have b:=nzprefix v m hv
 have p:bondProd u v m≠0:=by
   intro h;apply b;apply cancelF _ 0 (prodE u m) a;change prodE u m*prodE v m=0 at h;grind
 have d:=cancelF _ 0 _ p (show bondProd u v m*imbalance u v x m=bondProd u v m*0 by grind)
 have q:=parity_sums u v x m;constructor <;> grind

theorem measured (m p:Nat) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q) (x:R) (nz:x≠0) :
 let U:=fun k=>e.f (u m p k);let V:=fun k=>e.f (v m p k)
 (∃f:Nat→R,eigen m U V x f ∧ ∃k,k≤m ∧ f k≠0) →
 2*evenMass U V x m=total U V x m ∧ 2*oddMass U V x m=total U V x m := by
 intro U V h
 have root:poly (bond U V) x (m+1)=0:=(measured_spectrum m p e pos x).1.mp h
 apply equal_halves U V x m _ _ nz root
 · intro k hk;have s:=pos _ ((positive_hops m p k).1 hk);dsimp [U];grind
 · intro k hk;have s:=pos _ (positive_hops m p k).2;dsimp [V];grind
#print axioms measured
end LQG.Geometry.SpinParityProbabilities
