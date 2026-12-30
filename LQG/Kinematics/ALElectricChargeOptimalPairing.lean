import Std.Tactic
/-! Arbitrary many static SU(2) sources. A finite odd-spin support
is a Z2 current, not a chosen pairing. This constructive reduction
proves that some complete pairing of its odd boundary has no greater
metric cost, by removing loops and splicing repeated endpoints. -/
namespace LQG.Kinematics.ElectricTJoin
open Lean.Grind
variable {V R:Type} [DecidableEq V]
abbrev Edge (V:Type):=V×V
def turn (f:Bool)(a b:V):Edge V:=if f then (b,a) else (a,b)
def ep (p:Edge V)(v:V):Bool:=Bool.xor (decide (v=p.1)) (decide (v=p.2))
def bd (es:List (Edge V))(v:V):Bool:=match es with
 | []=>false | p::ps=>(ep p v).xor (bd ps v)
theorem oriented (f:Bool)(a b v:V):ep (turn f a b) v=ep (a,b) v:=by
 cases f <;>dsimp [turn,ep] <;>cases decide (v=a) <;>cases decide (v=b) <;>rfl
theorem cap (a v:V)(tail:List (Edge V)):bd ((a,a)::tail) v=bd tail v:=by
 dsimp [bd,ep];cases decide (v=a) <;>cases bd tail v <;>rfl
theorem splice (a b c v:V)(f g:Bool)(tail:List (Edge V)):
 bd ((turn f a b)::(turn g b c)::tail) v=bd ((a,c)::tail) v:=by
 simp only [bd,oriented];dsimp [ep]
 cases decide (v=a) <;>cases decide (v=b) <;>cases decide (v=c) <;>cases bd tail v <;>rfl
theorem perm_bd {es fs:List (Edge V)}(h:es.Perm fs)(v:V):bd es v=bd fs v:=by
 induction h with
 | nil=>rfl
 | cons p h ih=>simp only [bd,ih]
 | swap p q tail=>dsimp [bd];cases ep p v <;>cases ep q v <;>cases bd tail v <;>rfl
 | trans h k a b=>exact a.trans b
/-- Empty or pairwise vertex-disjoint proper edges, given without
committing to a numbering/orientation of the fusing edges. -/
def Matching (es:List (Edge V)):Prop:=
 (∀a tail,¬es.Perm ((a,a)::tail)) ∧
 (∀a b c f g tail,¬es.Perm ((turn f a b)::(turn g b c)::tail))
variable [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def cost (d:V→V→R):List (Edge V)→R
 | []=>0 | p::ps=>d p.1 p.2+cost d ps
theorem perm_cost (d:V→V→R){es fs:List (Edge V)}(h:es.Perm fs):cost d es=cost d fs:=by
 induction h with
 | nil=>rfl
 | cons p h ih=>simp only [cost,ih]
 | swap p q tail=>dsimp [cost];grind
 | trans h k a b=>exact a.trans b
theorem turn_cost (d:V→V→R)(sy:∀x y,d x y=d y x)(f:Bool)(a b:V):
 d (turn f a b).1 (turn f a b).2=d a b:=by cases f <;>simp [turn,sy b a]
theorem reduce_aux (d:V→V→R)(sy:∀x y,d x y=d y x)(diag:∀x,d x x=0)
 (tri:∀a b c,d a c≤d a b+d b c)(N:Nat):∀es:List (Edge V),es.length=N→
 ∃m:List (Edge V),Matching m ∧ (∀v,bd m v=bd es v) ∧ cost d m≤cost d es:=by
 induction N using Nat.strongRecOn with
 | ind N ih=>
   intro es hn
   by_cases looped:∃a tail,es.Perm ((a,a)::tail)
   · obtain ⟨a,tail,p⟩:=looped
     have l:=p.length_eq
     rw [List.length_cons,hn] at l
     obtain ⟨m,ok,par,cheap⟩:=ih tail.length (by omega) tail rfl
     refine ⟨m,ok,fun v=>(par v).trans ((perm_bd p v).trans (cap a v tail)).symm,?_⟩
     rw [perm_cost d p,cost,diag];grind
   by_cases joined:∃a b c f g tail,es.Perm ((turn f a b)::(turn g b c)::tail)
   · obtain ⟨a,b,c,f,g,tail,p⟩:=joined
     have l:=p.length_eq
     simp only [List.length_cons,hn] at l
     let t:List (Edge V):=(a,c)::tail
     have short:t.length<N:=by dsimp [t];omega
     obtain ⟨m,ok,par,cheap⟩:=ih t.length short t rfl
     refine ⟨m,ok,fun v=>(par v).trans ((perm_bd p v).trans (splice a b c v f g tail)).symm,?_⟩
     rw [perm_cost d p];simp only [cost,turn_cost d sy]
     change cost d m≤d a c+cost d tail at cheap
     have bound:=tri a b c;grind
   exact ⟨es,⟨fun a tail p=>looped ⟨a,tail,p⟩,
     fun a b c f g tail p=>joined ⟨a,b,c,f,g,tail,p⟩⟩,fun _=>rfl,by grind⟩
theorem pair_odd_boundary (d:V→V→R)(sy:∀x y,d x y=d y x)(diag:∀x,d x x=0)
 (tri:∀a b c,d a c≤d a b+d b c)(edges:List (Edge V)):
 ∃m:List (Edge V),Matching m ∧ (∀v,bd m v=bd edges v) ∧ cost d m≤cost d edges:=
 reduce_aux d sy diag tri edges.length edges rfl
theorem odd_cost (n:Nat)(odd:n%2=1):3≤n*(n+2):=by
 have a:1≤n:=by omega
 exact Nat.mul_le_mul a (show 3≤n+2 by omega)
#print axioms pair_odd_boundary
#print axioms odd_cost
end LQG.Kinematics.ElectricTJoin
