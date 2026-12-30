import LQG.Geometry.PairedInverseBudget
/-! Direct finite continuant barrier for the physical paired Jacobi path.
The positive row weights satisfy a scalar recurrence, so no infinitary
spectral theorem, determinant oracle, or matrix inverse is needed. -/
namespace LQG.Geometry.PairedContinuantBudget
open Lean.Grind
open LQG.Geometry.PairedInverseBudget LQG.Geometry.PairedInverseTransfer
open LQG.Geometry.PairedVolumeTrace
open LQG.Geometry.FourFaceFiniteTransform (sums sum_scale sum_congr)
open LQG.Geometry.FourFaceVolumeTrace (divide)

def row (m p i:Nat):Rat:=sums (i+1) (fun j=>invEntry m p i j)
def partialBudget (m p k:Nat):Rat:=sums k (row m p)
theorem diagonal (m p i:Nat) (hm:2*i+1≤m):
 ell m p (2*i+1)*invEntry m p i i=1 := by
 have h:=positive_link m p (2*i+1) (by omega) hm
 unfold invEntry
 rw [Nat.sub_self];change ell m p (2*i+1)*(ell m p (index i 0))⁻¹=1
 rw [show index i 0=2*i+1 by unfold index;omega]
 exact Field.mul_inv_cancel (by grind)
theorem step (m p i j:Nat) (hj:j≤i) (hm:2*(i+1)+1≤m):
 ell m p (2*(i+1)+1)*invEntry m p (i+1) j=ell m p (2*i+2)*invEntry m p i j := by
 have h:=positive_link m p (2*(i+1)+1) (by omega) hm
 unfold invEntry
 rw [show i+1-j=(i-j)+1 by omega,invSq]
 rw [show index j (i-j)+1=2*i+2 by unfold index;omega,
     show index j (i-j+1)=2*(i+1)+1 by unfold index;omega]
 have d:=divide (invSq m p j (i-j)*ell m p (2*i+2)) (ell m p (2*(i+1)+1)) (by grind)
 grind

theorem first (m p:Nat) (hm:0<m):ell m p 1*row m p 0=1 := by
 have h:=diagonal m p 0 (by omega)
 change ell m p 1*(0+invEntry m p 0 0)=1
 grind

theorem row_recur (m p i:Nat) (hm:2*(i+1)+1≤m):
 ell m p (2*(i+1)+1)*row m p (i+1)=1+ell m p (2*i+2)*row m p i := by
 let f:=fun j=>invEntry m p (i+1) j
 let g:=fun j=>invEntry m p i j
 have h:=sum_congr (i+1) (fun j=>ell m p (2*(i+1)+1)*f j)
        (fun j=>ell m p (2*i+2)*g j) (fun j hj=>step m p i j (by omega) hm)
 rw [sum_scale,sum_scale] at h
 have d:=diagonal m p (i+1) hm
 change ell m p (2*(i+1)+1)*(sums (i+1) f+f (i+1))=1+ell m p (2*i+2)*sums (i+1) g
 change ell m p (2*(i+1)+1)*f (i+1)=1 at d
 grind

theorem rows_nonnegative (m p i:Nat) (hi:i<count m):0≤row m p i := by
 have s:=sum_le (i+1) (fun _=>0) (fun j=>invEntry m p i j) (fun j hj=>by
   have h:=envelope m p j (i-j) (by unfold index;unfold count at hi;omega)
   exact Std.le_of_lt h.1)
 have z (k:Nat):sums k (fun _=>0)=0:=by
   induction k with
   | zero=>rfl
   | succ k ih=>rw [sums,ih];grind
 rw [z] at s;exact s

theorem prefix_le (m p i:Nat) (hi:i≤count m):partialBudget m p i≤total m p := by
 have increasing (k:Nat) (hk:i≤k) (h:k≤count m):partialBudget m p i≤partialBudget m p k := by
   induction k with
   | zero=>
     have e:i=0:=by omega
     rw [e];grind
   | succ k ih=>
     by_cases eq:i=k+1
     · rw [eq];grind
     · have z:=ih (by omega) (by omega);have r:=rows_nonnegative m p k (by omega)
       change partialBudget m p i≤partialBudget m p k+row m p k;grind
 exact increasing _ hi (by omega)

#print axioms row_recur
#print axioms prefix_le
end LQG.Geometry.PairedContinuantBudget
