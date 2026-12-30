import LQG.Geometry.PairedPhysicalTransfer
/-! Full recoupled grasp matrix for (j,j,l,l), j≥l. Polarized products
replace the equal-spin squares. Both neighboring terms, their signs and
the zero endpoints follow from actual Schwinger derivatives, with no
6j or pretabulated volume spectrum. -/
namespace LQG.Geometry.PairedVolumeColumns
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.PairedSpinorLift LQG.Geometry.PairedPhysicalTransfer
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 1900000

def cu (a b k:Rat) := -(k+1)*(a-k)*(b-k)
def cm (a b k:Rat) := (2*k+1)*(k*(k+1)+a*b)
def cd (a b k:Rat) := -k*(a+k+1)*(b+k+1)
def high (a b k:Rat) := (k+1)^2*(a-k)*(b-k)
def low (a b k:Rat) := k^2*(a+k+1)*(b+k+1)
def skew (m p:Nat) (f:Nat→Rat) (r:Nat) :=
 xApply (m+p) (Y m p f) r-Y m p (xApply (m+p) f) r

theorem mixed_jacobi (m p:Nat) (k:Rat) (r:Nat) :
 2*(2*k+1)*Y m p (P k) r=cu m ((m:Rat)+p) k*P (k+1) r+
 cm m ((m:Rat)+p) k*P k r+cd m ((m:Rat)+p) k*P (k-1) r := by
 cases r with
 | zero=>simp [Y,P,cu,cm,cd] <;> grind
 | succ r=>
   apply cancel _ _ (d r) (by have h:=denom_pos r;grind)
   simp only [Y]
   calc _ = 2*(2*k+1)*(((r:Rat)+1)*(2*(m:Rat)+p-r)*(d r*P k (r+1))+
      ((m:Rat)-r)*((m:Rat)+p-r)*d r*P k r) := by grind
        _ = cu m ((m:Rat)+p) k*(d r*P (k+1) (r+1))+cm m ((m:Rat)+p) k*(d r*P k (r+1))+
             cd m ((m:Rat)+p) k*(d r*P (k-1) (r+1)) := by rw [step,up_step,down_step];unfold cu cm cd d;grind
        _ = _ := by grind

theorem measured_pair (m p k:Nat) (hk:k≤m) (z:Boundary Rat) :
 lifted z .ab p (packet m (P k) (m+1))=(B0 z)^p*(eig (m+p) k*eval m (P k) z) ∧
 2*(2*(k:Rat)+1)*lifted z .ac p (packet m (P k) (m+1))=
 (B0 z)^p*(cu m ((m:Rat)+p) k*eval m (P ((k:Rat)+1)) z+
 cm m ((m:Rat)+p) k*eval m (P k) z+cd m ((m:Rat)+p) k*eval m (P ((k:Rat)-1)) z) := by
 constructor
 · rw [PairedPhysicalTransfer.x_transfer _ _ _ _ (off_chart _ _ (by omega))]
   apply congrArg (fun t=>(B0 z)^p*t);unfold eval;rw [←sum_scale];apply sum_congr;intro r _
   rw [diagonal];unfold eig;grind
 · rw [PairedPhysicalTransfer.y_transfer]
   rw [show 2*(2*(k:Rat)+1)*((B0 z)^p*eval m (Y m p (P k)) z)=(B0 z)^p*(2*(2*(k:Rat)+1)*eval m (Y m p (P k)) z) by grind]
   apply congrArg (fun t=>(B0 z)^p*t);unfold eval
   rw [←sum_scale,←sum_scale,←sum_scale,←sum_scale,←sum_add,←sum_add];apply sum_congr;intro r _
   calc _ = (2*(2*(k:Rat)+1)*Y m p (P k) r)*F m r z := by grind
        _ = _ := by rw [mixed_jacobi];grind

theorem skew_column (m p:Nat) (k:Rat) (r:Nat) :
 (2*k+1)*skew m p (P k) r=high m ((m:Rat)+p) k*P (k+1) r-low m ((m:Rat)+p) k*P (k-1) r := by
 let C:=2*(2*k+1);let u:=cu m ((m:Rat)+p) k;let t:=cm m ((m:Rat)+p) k;let v:=cd m ((m:Rat)+p) k
 have sp:(fun d=>C*Y m p (P k) d)=fun d=>u*P (k+1) d+t*P k d+v*P (k-1) d:=funext (mixed_jacobi m p k)
 have l:C*xApply (m+p) (Y m p (P k)) r=
   u*(eig (m+p) (k+1)*P (k+1) r)+t*(eig (m+p) k*P k r)+v*(eig (m+p) (k-1)*P (k-1) r) := by
   calc _ = xApply (m+p) (fun d=>C*Y m p (P k) d) r := by unfold xApply;grind
        _ = _ := by rw [sp,xlinear,diagonal,diagonal,diagonal];rfl
 have xe:xApply (m+p) (P k)=fun r=>eig (m+p) k*P k r:=funext (diagonal _ _)
 have yy (f:Nat→Rat) (s:Rat) (r:Nat):Y m p (fun i=>s*f i) r=s*Y m p f r := by cases r <;> simp only [Y] <;> grind
 have right:C*Y m p (xApply (m+p) (P k)) r=eig (m+p) k*(u*P (k+1) r+t*P k r+v*P (k-1) r) := by
   rw [xe,yy];have z:=congrFun sp r;grind
 unfold skew high low;dsimp [C,u,t,v,cu,cm,cd,eig] at l right
 simp only [Semiring.natCast_add] at l right;grind

theorem link (m p k:Nat) : high m ((m:Rat)+p) k*low m ((m:Rat)+p) ((k:Rat)+1)=
 ((k:Rat)+1)^4*(((m:Rat)+1)^2-((k:Rat)+1)^2)*(((m:Rat)+p+1)^2-((k:Rat)+1)^2) := by
 unfold high low;grind
#print axioms measured_pair
#print axioms skew_column
end LQG.Geometry.PairedVolumeColumns
