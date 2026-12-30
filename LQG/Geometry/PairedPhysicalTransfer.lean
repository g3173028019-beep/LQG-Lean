import LQG.Geometry.PairedMonomialTransfers
import LQG.Geometry.EqualSpinVolumeColumns
/-! Both matrix actions on an arbitrary homogeneous wave in the paired-spin
chart, evaluated by the physical mixed derivatives. Finite summation
ends are retained; no derivative, spin channel, or off-diagonal term is
supplied as a classical input. -/
namespace LQG.Geometry.PairedPhysicalTransfer
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.EqualSpinShapeTransfer
open LQG.Geometry.FourSpinorJets LQG.Geometry.PairedSpinorLift LQG.Geometry.PairedMonomialTransfers
open LQG.Geometry.FourFaceFiniteTransform LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 1950000
def Y (m p:Nat) (f:Nat→Rat) : Nat→Rat
 | 0=>0 | k+1=>((k:Rat)+1)*(2*(m:Rat)+p-k)*f (k+1)+((m:Rat)-k)*((m:Rat)+p-k)*f k

theorem add (z:Boundary Rat) (b:Pair) (p:Nat) (f g:Poly Rat) (a:Rat):
 lifted z b p (combine f g a)=lifted z b p f+a*lifted z b p g := by
 unfold lifted;simp only [combine,jEval,jc,jm,ja];grind
theorem expanded (m p len:Nat) (f:Nat→Rat) (z:Boundary Rat) (b:Pair):
 lifted z b p (packet m f len)=sums len (fun k=>f k*lifted z b p (mon (m-k) k)) := by
 induction len with
 | zero=>simp [packet,lifted,jEval,jm,jc,sums] <;> grind
 | succ len ih=>simp only [packet,add,ih,sums]

theorem x_transfer (m p:Nat) (f:Nat→Rat) (z:Boundary Rat) (hz:f (m+1)=0):
 lifted z .ab p (packet m f (m+1))=(B0 z)^p*eval m (xApply (m+p) f) z := by
 let s:Rat:=(p:Rat)*(2*(m:Rat)+(p:Rat)+1)
 have q:lifted z .ab p (packet m f (m+1))=(B0 z)^p*(pairAct z .ab (packet m f (m+1))+s*eval m f z) := by
   rw [expanded,actual_packet];unfold eval;rw [←sum_scale,←sum_add,←sum_scale]
   apply sum_congr;intro k hk;rw [x_monomial _ _ _ (by omega),(monomial _ _ (by omega) _).1]
   unfold xDiag;simp only [Semiring.natCast_add];dsimp [s];grind
 rw [q,LQG.Geometry.FourFaceFiniteTransform.x_transfer _ _ _ hz];apply congrArg (fun y=>B0 z^p*y);unfold eval
 rw [←sum_scale,←sum_add];apply sum_congr;intro k _;unfold xApply;simp only [Semiring.natCast_add];dsimp [s];grind

def inc (m p:Nat) (f:Nat→Rat) (z:Boundary Rat) : Nat→Rat
 | 0=>0 | k+1=>((m:Rat)-k)*((m:Rat)+(p:Rat)-k)*f k*F m (k+1) z
theorem y_transfer (m p:Nat) (f:Nat→Rat) (z:Boundary Rat):
 lifted z .ac p (packet m f (m+1))=(B0 z)^p*eval m (Y m p f) z := by
 let h:=fun k=>f k*liftUp p (m-k) k (U z) (V z)
 have same:sums m (fun k=>inc m p f z (k+1))=sums m h := by
   apply sum_congr;intro k hk;dsimp [h,inc];rw [PairedMonomialTransfers.upper_step _ _ _ _ hk];grind
 have tr:sums (m+1) h=sums (m+1) (inc m p f z) := by
   have sh:=sum_shift m (inc m p f z);rw [same] at sh;simp only [sums]
   have e:h m=0:=by simp [h,liftUp,first] <;> grind
   change sums m h+0=sums m _+_ at sh;rw [e];grind
 rw [expanded]
 have src:sums (m+1) (fun k=>f k*lifted z .ac p (mon (m-k) k))=
   (B0 z)^p*sums (m+1) (fun k=>f k*(ydiag m p k*F m k z)+h k) := by
   rw [←sum_scale];apply sum_congr;intro k hk;rw [y_monomial _ _ _ (by omega)];dsimp [h];grind
 rw [src,sum_add,tr,←sum_add];apply congrArg (fun y=>B0 z^p*y);unfold eval;apply sum_congr;intro k _
 cases k <;> simp only [inc,Y,ydiag,Semiring.natCast_succ] <;> grind
#print axioms x_transfer
#print axioms y_transfer
end LQG.Geometry.PairedPhysicalTransfer
