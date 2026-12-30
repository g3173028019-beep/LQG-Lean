import LQG.Kinematics.MatterDetourALHop
/-! Deduce a genuine nonclosability obstruction from the actual mutually
orthogonal analytic arc states (norm squared 2) and their identical hopping
image 2D (D=left+right double, norm squared 2). Real rational coefficients
suffice: this is an explicit null sequence in the ordinary complex AL
Hilbert space. No kinematical adjoint is identified with a rigged one. -/
namespace LQG.Kinematics.Matter.Detours.Norm
open Lean.Grind Std
def sums : Nat→(Nat→Rat)→Rat | 0,_=>0 | n+1,f=>sums n f+f n
theorem sum_const (N:Nat) (r:Rat):sums N (fun _=>r)=(N:Rat)*r:=by
 induction N with
 | zero=>dsimp [sums];grind
 | succ n ih=>dsimp [sums];rw [ih,Semiring.natCast_succ];grind
structure Packet where
 size:Nat
 amp:Nat→Rat
def mass (p:Packet):Rat:=sums p.size p.amp
def ordinarySq (p:Packet):Rat:=2*sums p.size (fun j=>(p.amp j)^2)
def erase (p:Packet):Rat:=2*mass p
def outputSq (p:Packet):Rat:=2*(erase p)^2
/-- Exactly n+1 different genuine arc packets with equal coefficient. -/
def average (n:Nat):Packet:=⟨n+1,fun _=>((n:Rat)+1)⁻¹⟩
theorem avg_exact (n:Nat):mass (average n)=1 ∧ ordinarySq (average n)=2*((n:Rat)+1)⁻¹ ∧
 erase (average n)=2 ∧ outputSq (average n)=8:=by
 have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have nz:(n:Rat)+1≠0:=by grind
 have inv:=Field.mul_inv_cancel nz
 dsimp [ordinarySq,average,mass,outputSq,erase];rw [sum_const,sum_const,Semiring.natCast_succ];grind
/-- Comparison with every inverse positive integer is a cofinal family
of ordinary norm-squared tolerances at zero. -/
def goesToZero (F:Nat→Packet):Prop:=∀k:Nat,∃N,∀n:Nat,N≤n→(k:Rat)*ordinarySq (F n)≤1
theorem average_vanishes:goesToZero average:=by
 intro k;refine ⟨k+k,?_⟩;intro n hn
 have h:(k:Rat)+(k:Rat)≤(n:Rat):=by exact_mod_cast hn
 have nn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have hp:0<(n:Rat)+1:=by grind
 have ip:=Field.IsOrdered.inv_pos_iff.mpr hp
 have inv:=Field.mul_inv_cancel (show (n:Rat)+1≠0 by grind)
 have hle:(k:Rat)+(k:Rat)≤(n:Rat)+1:=by grind
 have sign:=OrderedRing.mul_nonneg (show 0≤(n:Rat)+1-((k:Rat)+(k:Rat)) by grind)
    (show 0≤((n:Rat)+1)⁻¹ by grind)
 rw [(avg_exact n).2.1];grind

/-- Necessary condition for any closed extension in the original norm:
a sequence tending to 0 whose images are the same vector cannot have a
nonzero image. It is sufficient here to test literal equalities in the
one-dimensional target, rather than arbitrary sequences in that target. -/
def closedNecessary (a:Packet→Rat):Prop:=∀F:Nat→Packet,goesToZero F→∀v:Rat,(∀n,a (F n)=v)→v=0
theorem no_closed_extension:¬closedNecessary erase:=by
 intro h;have z:=h average average_vanishes 2 (fun n=>(avg_exact n).2.2.1);contradiction
theorem no_equivariant_weight (w:Rat) (hn:w≠0):
 ¬closedNecessary (fun p=>w*mass p):=by
 intro h
 apply hn;apply h average average_vanishes w
 intro n;change w*mass (average n)=w;rw [(avg_exact n).1];grind
#print axioms no_closed_extension
#print axioms no_equivariant_weight
end LQG.Kinematics.Matter.Detours.Norm
