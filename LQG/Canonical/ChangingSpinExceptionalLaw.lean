import LQG.Canonical.ChangingSpinRateReduction
namespace LQG.Canonical.ExceptionalLaw
open Lean.Grind Std
variable {R:Type}[Field R]
def cass(k u v:R):R:=v^2-k*u*v+u^2
theorem conserved(k u v:R):cass k v (k*v-u)=cass k u v:=by unfold cass;grind
theorem all_steps(k:R)(u:Nat→R)(h:∀n,u (n+2)=k*u (n+1)-u n)(n:Nat):cass k (u n) (u (n+1))=cass k (u 0) (u 1):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [h n,conserved];exact ih
/-- c normalized to 1, fictitious u₀=4. ω is λ, A=D₄−D₂, B=D₄−D₁. -/
theorem eliminated(g A B b k u:R)(spine:b*k=g*B)(root:4*b*u=g*A)(tail:cass k 4 u=0):
 g^2*A*(16*B-A)=256*b^2:=by
 have t:=congrArg (fun z:R=>16*b^2*z) tail
 have e:(4*b*u)^2-16*(b*k)*(4*b*u)+256*b^2=0:=by dsimp [cass] at t;grind
 rw [spine,root] at e;grind
/-- Signed (−,+) vs (−,−) weights use actual ZLM rates with double wall. -/
theorem physical:
 ShellRates.rate 1 false=1/12 ∧ ShellRates.rate 1 true=1/24 ∧
 ShellRates.rate 2 false=4/3 ∧ ShellRates.rate 2 true=2/3 ∧
 ShellRates.rate 3 false=75/32 ∧ ShellRates.rate 3 true=45/32 ∧
 ShellRates.rate 4 false=18/5 ∧ ShellRates.rate 4 true=12/5 ∧
 ShellRates.rate 5 false=245/48:=by decide +kernel
theorem return_weights:
 ShellRates.rate 2 true / ShellRates.rate 3 false=64/225 ∧
 ShellRates.rate 1 true / ShellRates.rate 3 false=4/225 ∧
 ShellRates.rate 4 true / ShellRates.rate 5 false=(24/35)^2 ∧
 ShellRates.rate 4 false / ShellRates.rate 3 false=192/125 ∧
 ShellRates.rate 3 true / ShellRates.rate 3 false=3/5:=by decide +kernel
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Sufficient sharp inequalities for both geometric ℓ² sums. -/
theorem motif_small(A B x eta:R)(a:0<A)(order:A<B)(x0:0≤x)(root:(16*B-A)*x=A)(h:225*(1-x)*eta=64):
 15*x<1 ∧ 0<eta ∧ eta<1:=by
 have gain:15*x<1:=by
   apply Classical.byContradiction;intro bad
   have p:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:R)≤15*x by grind) (Std.le_of_lt a)
   have q:=OrderedRing.mul_nonneg (show 0≤B-A by grind) x0
   have xp:0<x:=by grind
   have q':=OrderedRing.mul_pos (show 0<B-A by grind) xp
   grind
 have pos:0<225*(1-x):=by grind
 have eh:0<eta:=by
   apply Classical.byContradiction;intro bad
   have w:=OrderedRing.mul_nonneg (Std.le_of_lt pos) (show 0≤ -eta by grind);grind
 have e1:eta<1:=by
   apply Classical.byContradiction;intro bad
   have u:=OrderedRing.mul_le_mul_of_nonneg_left (show (1:R)≤eta by grind) (Std.le_of_lt pos);grind
 exact ⟨gain,eh,e1⟩
theorem strict_window(g A B b:R)(a:1<A)(a':2*A<3)(b':3<2*B)(norm:12*b^2=1)(candidate:g^2*A*(16*B-A)=256*b^2):g^2<1:=by
 have p:0<A-1:=by grind
 have q:0<16*B-A:=by grind
 have m:=OrderedRing.mul_pos p q
 have z:0<A*(16*B-A):=by grind
 apply Classical.byContradiction;intro no
 have w:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:R)≤g^2 by grind) (Std.le_of_lt z)
 grind
#print axioms eliminated
#print axioms return_weights
#print axioms motif_small
#print axioms strict_window
end LQG.Canonical.ExceptionalLaw
