import LQG.Geometry.PairedVolumeColumns
import LQG.Geometry.FourFaceVolumeTrace
/-! Trace of two actual commutator insertions in the full paired magnetic
space. Coordinates here multiply bare P_k; their metric need not be
orthonormal to take the trace. -/
namespace LQG.Geometry.PairedVolumeTrace
open Lean.Grind LQG.Geometry.PairedVolumeColumns LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceVolumeTrace
set_option maxHeartbeats 1800000

def u (m p k:Nat) : Rat := high m ((m:Rat)+p) k/wt k
def v (m p k:Nat) : Rat := low m ((m:Rat)+p) ((k:Rat)+1)/wt (k+1)
def falling (m p:Nat) : Nat→Rat | 0=>0 | k+1=>v m p k
def act (m p:Nat) (f:Nat→Rat) : Nat→Rat
 | 0=> -v m p 0*f 1 | k+1=>u m p k*f k-v m p (k+1)*f (k+2)
def ell (m p:Nat) : Nat→Rat | 0=>0 | k+1=>u m p k*v m p k
def diag (m p k:Nat) := -act m p (act m p (basis k)) k
def Q2 (m p:Nat) := sums (m+1) (diag m p)/(16*((m:Rat)+1))

theorem falling_value (m p k:Nat) : wt k*falling m p k=low m ((m:Rat)+p) k := by
 cases k with
 | zero=>simp [falling,low] <;> grind
 | succ k=>have h:wt (k+1)*v m p k=low m ((m:Rat)+p) ((k:Rat)+1):=divide _ _ (wtNz _)
           simpa only [falling,Semiring.natCast_succ] using h

/-- Every entry is read from the two true Schwinger actions on P_k.
This is the column-to-path identification, including k=0. -/
theorem column (m p k r:Nat) : skew m p (P k) r=
 u m p k*P ((k:Rat)+1) r-falling m p k*P ((k:Rat)-1) r := by
 have h:=skew_column m p (k:Rat) r
 have a:wt k*u m p k=high m ((m:Rat)+p) k:=divide _ _ (wtNz _)
 have b:=falling_value m p k
 apply cancel _ _ (wt k) (wtNz _)
 change wt k*skew m p (P k) r=_ at h
 rw [h,←a,←b];grind

theorem local_diag (m p k:Nat) : diag m p k=ell m p k+ell m p (k+1) := by
 cases k with
 | zero=>simp [diag,ell,act,basis] <;> grind
 | succ k=>simp [diag,ell,act,basis] <;> grind

theorem endpoint (m p:Nat) : u m p m=0 ∧ ell m p (m+1)=0 := by
 have e:u m p m=0:=by unfold u high;rw [Field.div_eq_mul_inv];grind
 exact ⟨e,by change u m p m*v m p m=0;rw [e];grind⟩

theorem trace_twice (m p:Nat) : sums (m+1) (diag m p)=2*sums (m+1) (ell m p) := by
 rw [show diag m p=(fun k=>ell m p k+ell m p (k+1)) from funext (local_diag m p),sum_add]
 have e:=sum_shift (m+1) (ell m p);rw [(endpoint _ _).2] at e;change sums _ _+0=_ at e;grind
theorem weight_product (m p k:Nat) : wt k*wt (k+1)*ell m p (k+1)=
 ((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2)*(((m:Rat)+p+1)^2-((k:Rat)+1)^2) := by
 have a:wt k*u m p k=high m ((m:Rat)+p) k:=divide _ _ (wtNz _)
 have b:wt (k+1)*v m p k=low m ((m:Rat)+p) ((k:Rat)+1):=divide _ _ (wtNz _)
 calc _ = (wt k*u m p k)*(wt (k+1)*v m p k) := by unfold ell;grind
      _ = _ := by rw [a,b,PairedVolumeColumns.link]
#print axioms column
#print axioms trace_twice
end LQG.Geometry.PairedVolumeTrace
