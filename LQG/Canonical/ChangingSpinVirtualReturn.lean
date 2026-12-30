import LQG.Canonical.ChangingSpinLowBlock
import LQG.Canonical.ChangingSpinFormPhysical
namespace LQG.Canonical.LowBlock
open Lean.Grind Std SpinForm ConeHP
def returned(p:W):W:=false::false::true::p
def adj(p q:W):Prop:=∃b:Bool,q=b::p ∨ p=b::q
theorem lengths(p q:W)(h:adj p q):q.length=p.length+1 ∨ p.length=q.length+1:=by
 rcases h with ⟨b,e|e⟩
 · exact Or.inl (by rw [e,List.length_cons])
 · exact Or.inr (by rw [e,List.length_cons])
/-- Only high pair linking p to the first returned low history. -/
theorem only_bridge(p u v:W)(a:cross p u)(d:cross (returned p) v)(link:adj u v):
 u=true::p ∧ v=false::true::p:=by
 have x:=lengths p u ((all_edges p u).mp a).2.2
 have y:=lengths (returned p) v ((all_edges (returned p) v).mp d).2.2
 have z:=lengths u v link
 have r:(returned p).length=p.length+3:=by simp only [returned,List.length_cons] <;>omega
 have U:u.length=p.length+1:=by omega
 have V:v.length=(returned p).length-1:=by omega
 constructor
 · rcases a with ⟨_,e⟩|⟨_,e⟩
   · exact e
   · have L:=congrArg List.length e;simp only [List.length_cons] at L;omega
 · rcases d with ⟨_,e⟩|⟨_,e⟩
   · have L:=congrArg List.length e;simp only [List.length_cons] at L;omega
   · change false::(false::true::p)=false::v at e;exact (List.cons.inj e).2.symm
theorem actual_bridge(p:W)(low:s p=1):
 cross p (true::p) ∧ adj (true::p) (false::true::p) ∧ cross (returned p) (false::true::p):=by
 refine ⟨Or.inl ⟨low,rfl⟩,⟨false,Or.inl rfl⟩,Or.inr ⟨?_,rfl⟩⟩
 change max 2 (max 2 (s p)+1)-1=2;omega
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem posroot {J:RatLift R}(Q:Roots J)(q:Rat)(pos:0<q):0<Q.magnitude q:=by
 have p:=J_mul_pos J q pos;have z:=Q.square q (Rat.le_of_lt pos);have y:=Q.nonneg q (Rat.le_of_lt pos)
 apply Classical.byContradiction;intro n
 have e:Q.magnitude q=0:=by grind
 rw [e] at z;grind
/-- Actual signed hopping product for this non-diagonal three-edge passage. -/
theorem signed_virtual {J:RatLift R}(Q:Roots J):
 let c:=signed Q 0 true*signed Q 2 false*signed Q 1 false;
 c<0 ∧ c^2=J.f (25/192):=by
 have e:ShellRates.rate 1 true*ShellRates.rate 3 false*ShellRates.rate 2 false=25/192:=by decide +kernel
 have E:=congrArg J.f e
 rw [J.times,J.times] at E
 have x:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive 1 true));have y:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive 3 false));have z:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive 2 false))
 have X:=posroot Q _ (ShellRates.all_positive 1 true);have Y:=posroot Q _ (ShellRates.all_positive 3 false);have Z:=posroot Q _ (ShellRates.all_positive 2 false)
 have P:=OrderedRing.mul_pos (OrderedRing.mul_pos X Y) Z
 rw [←x,←y,←z] at E
 dsimp only [signed];simp only [ite_true,Bool.false_eq_true,ite_false];constructor <;>grind
#print axioms only_bridge
#print axioms signed_virtual
end LQG.Canonical.LowBlock
