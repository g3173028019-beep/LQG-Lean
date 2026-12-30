import LQG.Canonical.ChangingSpinRateReduction
namespace LQG.Canonical.LowBlock
open Lean.Grind Std
abbrev W:=ChangingSpinHistory.Word
abbrev s:=ChangingSpinHistory.twice
theorem spos(p:W):1≤s p:=by
 cases p with
 | nil=>decide
 | cons b p=>cases b <;>simp only [s,ChangingSpinHistory.twice] <;>omega
/-- First argument terminal half-spin, second argument high-spin. -/
def cross(p q:W):Prop:=(s p=1 ∧ q=true::p) ∨ (s q=2 ∧ p=false::q)
theorem all_edges(p q:W):cross p q ↔ s p=1 ∧ 2≤s q ∧ (∃b:Bool,q=b::p ∨ p=b::q):=by
 constructor
 · rintro (⟨low,rfl⟩ | ⟨high,rfl⟩)
   · exact ⟨low,by change 2≤max 2 (s p)+1;omega, true,Or.inl rfl⟩
   · exact ⟨by change max 2 (s q)-1=1;omega,by omega,false,Or.inr rfl⟩
 · rintro ⟨low,high,b,h|h⟩
   · subst q
     cases b with
     | false=>change 2≤max 2 (s p)-1 at high;omega
     | true=>exact Or.inl ⟨low,rfl⟩
   · subst p
     cases b with
     | false=>change max 2 (s q)-1=1 at low;exact Or.inr ⟨by omega,rfl⟩
     | true=>change max 2 (s q)+1=1 at low;omega
/-- Distinct low columns have disjoint high targets (hence V*V is diagonal). -/
theorem unique_source(p r q:W)(hp:cross p q)(hr:cross r q):p=r:=by
 rcases hp with ⟨lp,ep⟩|⟨hq,ep⟩ <;>rcases hr with ⟨lr,er⟩|⟨hq',er⟩
 · exact (List.cons.inj (ep.symm.trans er)).2
 · have t:s q=3:=by rw [ep];change max 2 (s p)+1=3;omega
   omega
 · have t:s q=3:=by rw [er];change max 2 (s r)+1=3;omega
   omega
 · exact ep.trans er.symm

def entry:W→Bool | []=>false | b::q=>!b && decide (s q=2)
def backSq:W→Rat | []=>0 | b::q=>if !b && decide (s q=2) then ShellRates.rate (s q) false else 0
def columnSq(p:W):Rat:=ShellRates.rate (s p) true+backSq p
theorem weights:ShellRates.rate 1 true=1/24 ∧ ShellRates.rate 1 false=1/12 ∧ ShellRates.rate 2 false=4/3:=by decide +kernel
theorem cross_sq(p:W)(low:s p=1):columnSq p=1/24+(if entry p then 4/3 else 0):=by
 unfold columnSq;rw [low,weights.1]
 cases p with
 | nil=>rfl
 | cons b q=>cases b <;>by_cases hi:s q=2 <;>simp [entry,backSq,hi,weights.2.2]
theorem cross_max(p:W)(low:s p=1):columnSq p≤11/8:=by
 rw [cross_sq p low];cases entry p <;>decide +kernel
#print axioms all_edges
#print axioms unique_source
#print axioms cross_sq
end LQG.Canonical.LowBlock
