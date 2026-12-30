import LQG.Kinematics.CyclicWilsonProjectedNorm
import LQG.Kinematics.FourContactWilsonAverage
/-! Recover the previously computed 7/16 directly from the original
two independent *carrier endpoint frames* at each mark and two shared
loop seeds. No independence of the gauge-invariant mixed traces is
assumed. At each genuine intersection the actual words have one common
basepoint. Cyclic projection is over the four contact points of a
specified whole-space diffeomorphism. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u w
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def rebase (b k:Spin R):Spin R:=b⁻¹*k*b
def word (k m a b:Spin R):R:=(rebase a m*rebase b k).val.tr
theorem true_word {P:Type w} (K:Bool→P→Prop) (u:Coordinates (S K) (Spin R)) (p:Hit K):
    mixedTrace K (read (S K) u) p=
      word (u.cycle true) (u.cycle false) (u.leg false (slot K false p)) (u.leg true (slot K true p)):=by
  change ((_⁻¹*deckPower _ 1*_)*(_⁻¹*deckPower _ 1*_):Spin R).val.tr=_
  rw [power_one,power_one];rfl
private theorem rotate_trace (a b:Spin R):(a*b).val.tr=(b*a).val.tr:=Q.tr_cyclic ..
theorem based_trace (b k:Spin R):(rebase b k).val.tr=k.val.tr:=by
  unfold rebase;rw [rotate_trace _ b];simp only [←assoc,inverseR,unitL]
theorem measured (k m a b:Spin R):word k m a b=probe (rebase b k) m a:=by
  let v:=rebase b k
  change (((a⁻¹*m*a)*v):Spin R).val.tr=(((a*v*a⁻¹)*m):Spin R).val.tr
  rw [show (a⁻¹*m*a)*v=(a⁻¹*m)*(a*v) from by simp only [assoc],
    rotate_trace (a⁻¹*m) (a*v)];simp only [assoc]
theorem fixed_classes (b k m:Spin R):
    midpoint (rebase b k) m=midpoint k m ∧ variance (rebase b k) m=variance k m:=by
  have a:=based_trace b k;have s:(rebase b k).val.s=k.val.s:=by dsimp only [Q.tr] at a;grind
  unfold midpoint variance tr2;rw [s,a];exact ⟨rfl,rfl⟩
def sampleWords (M:Mean R) (k m:Spin R):Nat→R→R
  | 0,z=>z*z
  | n+1,z=>M.I (fun b=>M.I (fun a=>sampleWords M k m n (z+word k m a b)))
theorem from_physical_frames (M:Mean R) (k m:Spin R) (n:Nat) (z:R):
    sampleWords M k m n z=addSites M k m n z (fun t=>t*t):=by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>
    let t:R:=size n;let d:=midpoint k m;let v:=variance k m
    have single (b:Spin R):(fun a=>sampleWords M k m n (z+word k m a b))=
        (fun a=>(z+t*d+probe (rebase b k) m a)*(z+t*d+probe (rebase b k) m a)+t*v):=by
      funext a;rw [ih,add_square,measured];unfold t d v;grind
    have both:(fun b=>M.I (fun a=>sampleWords M k m n (z+word k m a b)))=
        (fun _=> (z+t*d+d)*(z+t*d+d)+v+t*v):=by
      funext b;rw [single,shifted,(fixed_classes b k m).1,(fixed_classes b k m).2]
    change M.I _=_;rw [both,M.norm,add_square];change _=(z+(t+1)*d)*(z+(t+1)*d)+(t+1)*v;grind
def rawProject (M:Mean R) (n:Nat):R:=
  (size n:R)⁻¹*(size n:R)⁻¹*M.I (fun k=>M.I (fun m=>sampleWords M k m n 0))
theorem agrees (M:Mean R) (n:Nat):rawProject M n=projectedNorm M n:=by
  unfold rawProject projectedNorm totalNorm;simp only [from_physical_frames]
theorem four_site_overlap (M:Mean R):16*rawProject M 4=7:=by rw [agrees];exact four_exact M
#print axioms true_word
#print axioms from_physical_frames
#print axioms four_site_overlap
end LQG.Kinematics.PetalOrientation.MixedOrbit
