import LQG.Canonical.ChangingSpinLayerPacket
/-! Control of the spin drift throughout a full binary trial subtree.
Keeping the label initially 2S+L+1 ensures all vertices at depth ≤L
remain above the exceptional wall and their Casimir root lies between
S and S+L+2. No assumption of constant spin along the packet. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP ConePencil
variable {X R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def tip(next:X→Bool→X)(s:X):V n→X
  | .root=>s
  | .child b p=>tip next (next s b) p

theorem node_bounds (next:X→Bool→X)(r:X→Bool→R)(unitRow:∀s,(r s true)^2+(r s false)^2=1)
    (v:X→R)(n:Nat)(s:X)(l u:R)(point:∀p:V n,l≤v (tip next s p) ∧ v (tip next s p)≤u):
    ((n:R)+1)*l≤nodeSum next r v n s ∧ nodeSum next r v n s≤((n:R)+1)*u:=by
  induction n generalizing s with
  | zero=>
    have h:=point .root;simp only [tip] at h;simp only [nodeSum,Semiring.natCast_zero];constructor <;>grind
  | succ n ih=>
    have root:=point .root
    have up:=ih (next s true) (fun p=>point (.child true p))
    have dn:=ih (next s false) (fun p=>point (.child false p))
    have p:0≤(r s true)^2:=OrderedRing.sq_nonneg
    have q:0≤(r s false)^2:=OrderedRing.sq_nonneg
    have lo:=OrderedRing.mul_le_mul_of_nonneg_left up.1 p
    have hi:=OrderedRing.mul_le_mul_of_nonneg_left up.2 p
    have lo':=OrderedRing.mul_le_mul_of_nonneg_left dn.1 q
    have hi':=OrderedRing.mul_le_mul_of_nonneg_left dn.2 q
    have el:=congrArg (fun a:R=>a*((n:R)+1)*l) (unitRow s)
    have eu:=congrArg (fun a:R=>a*((n:R)+1)*u) (unitRow s)
    simp only [tip] at root
    simp only [nodeSum,Semiring.natCast_succ];constructor <;>grind

theorem spin_step_nat (t:Nat)(b:Bool)(hi:1≤t):
    nextT t b≤t+1 ∧ t≤nextT t b+1:=by
  unfold nextT ShellRates.next
  cases b <;>simp [Nat.max_eq_right (show 2≤t+1 by omega)] <;>omega
theorem spin_drift(n t:Nat)(h:n+1≤t)(p:V n):
    t≤tip nextT t p+n ∧ tip nextT t p≤t+n ∧ 1≤tip nextT t p:=by
  induction p generalizing t with
  | root=>simp only [tip];omega
  | @child n b p ih=>
    have bound:=spin_step_nat t b (by omega)
    have s:=ih (nextT t b) (by omega)
    simp only [tip];omega

theorem J_nat(J:RatLift R)(n:Nat):J.f (n:Rat)=(n:R):=by
  induction n with
  | zero=>rw [Rat.natCast_ofNat,J_zero,Semiring.natCast_zero]
  | succ n ih=>rw [Rat.natCast_add,Rat.natCast_ofNat,J.plus,J.one,ih,Semiring.natCast_succ]

theorem physical_window {J:RatLift R}(Q:Roots J)(S L k:Nat)(hk:k≤L)(p:V k):
    let t:=tip nextT (2*S+L+1) p
    ((S:R)≤onSite Q t ∧ onSite Q t≤(S:R)+(L:R)+2) ∧ outgoing Q t=onSite Q t:=by
  let t:=tip nextT (2*S+L+1) p
  have d:=spin_drift k (2*S+L+1) (by omega) p
  change (2*S+L+1)≤t+k ∧ t≤2*S+L+1+k ∧ 1≤t at d
  have low:2*S≤t+1:=by omega
  have high:t+2≤2*(S+L+2):=by omega
  have a:=Rat.natCast_le_natCast.mpr low
  have b:=Rat.natCast_le_natCast.mpr high
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at a b
  have v:=on_bounds Q (t+1)
  have lo:(S:Rat)≤((t+1:Nat):Rat)/2:=by simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  have hi:(((t+1:Nat):Rat)+1)/2≤(S+L+2:Nat):=by simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  have l:=J_mono J _ _ lo;have r:=J_mono J _ _ hi
  rw [J_nat J S] at l
  have hiR:J.f ((S+L+2:Nat):Rat)=(S:R)+(L:R)+2:=by
    rw [J_nat J (S+L+2),Semiring.natCast_add (α:=R) (S+L) 2,
      Semiring.natCast_add (α:=R) S L]
    have two:((2:Nat):R)=2:=Semiring.natCast_eq_ofNat (α:=R) 2
    rw [two]
  rw [hiR] at r
  have u1:(S:R)≤onSite Q t:=Std.le_trans l v.1
  have u2:onSite Q t≤(S:R)+(L:R)+2:=by
    have τ:=Std.le_trans v.2 r;exact τ
  exact ⟨⟨u1,u2⟩,(coefficients Q).2.2.2.2 t d.2.2⟩
#print axioms node_bounds
#print axioms spin_drift
#print axioms physical_window
end LQG.Canonical.SpinForm
