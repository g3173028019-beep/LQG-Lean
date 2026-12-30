import LQG.Canonical.ChangingSpinEssentialPacking
namespace LQG.Canonical.ExceptionalVirial
open Lean.Grind Std WallTransfer ConeGraft
variable {R:Type}[CommRing R]
/-- [H_s,J_w] on EVERY test packet, nontrivial return walk w=b::p. -/
theorem defect(d:Nat→R)(a:Nat→Bool→R)(s:Nat)(b:Bool)(p q:List Bool)(f:List Bool→R)
 (closed:label s (b::p)=s):WallTransfer.H d a s (pad (b::p) f) q=
 pad (b::p) (WallTransfer.H d a s f) q+a (label s p) b*f []*ket p q:=by
 by_cases h:lies (b::p) q
 · obtain ⟨t,rfl⟩:=h
   have z:=graft_inside d a s p b (0:R) f t
   simp only [pencil,Semiring.zero_mul] at z
   rw [closed] at z
   have ne:p≠t++(b::p):=fun e=>parent_out p b ⟨t,e.symm⟩
   rw [inside,ket,ite_eq_right ne];grind
 · have z:=graft_outside d a s p q b (0:R) f h
   simp only [pencil,Semiring.zero_mul] at z
   rw [outside (b::p) (WallTransfer.H d a s f) q h];grind
/-- Includes 3→2→3 and 1→1; the reverse of 2→1 is genuinely absent. -/
theorem loops(s:Nat)(hs:3≤s):label s [false,true]=s ∧ label s [true,false]=s:=by
 simp only [label,ShellRates.next,Bool.false_eq_true,ite_false,ite_true];omega
theorem wall:label 1 [false]=1 ∧ label 2 [false,true]=2 ∧ label 2 [true,false]=3:=by decide +kernel
theorem closed_at_three(s:Nat)(w:List Bool)(three:label s w=3):label s (false::w)=2:=by
 rw [label,three];rfl
/-- First-nonzero-layer sibling test; no claim that root-cyclic is the whole graph. -/
theorem split(s:Nat)(lam:R)(d:Nat→R)(distinct:∀i j,d i=d j→i=j)(vis:Nat→Prop)
 (noone:¬vis 1)(pin:∀n,3≤n→vis n→lam=d n)(up:vis (ShellRates.next s true))(down:vis (ShellRates.next s false))(pos:1≤s):s=3 ∧ lam=d 4 ∧ vis 2:=by
 have lower:3≤s:=by
   apply Classical.byContradiction;intro h
   have e:ShellRates.next s false=1:=by simp [ShellRates.next];omega
   exact noone (e ▸ down)
 have U:ShellRates.next s true=s+1:=by simp [ShellRates.next];omega
 have D:ShellRates.next s false=s-1:=by simp [ShellRates.next];omega
 rw [U] at up;rw [D] at down
 have eq:s=3:=by
   apply Classical.byContradiction;intro n
   have l:=pin _ (show 3≤s+1 by omega) up;have r:=pin _ (show 3≤s-1 by omega) down
   have bad:=distinct _ _ (l.symm.trans r);omega
 subst s;exact ⟨rfl,pin 4 (by decide) up,down⟩
#print axioms defect
#print axioms split
end LQG.Canonical.ExceptionalVirial
