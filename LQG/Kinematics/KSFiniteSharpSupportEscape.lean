import LQG.Kinematics.KSExtendedWeylWord
/-! One actual resolved component of a smooth direction D detects
at most one translation parameter per pair of sharp labels. Finite
unions give a concrete exclusion set for any two finite-spin packets;
this is the dense-core weak-null test for arbitrarily small KS
background translations. No Riemann approximation to an L² norm. -/
namespace LQG.Kinematics.KS.WeylWord
open Lean.Grind
variable {I R:Type}[CommRing R]
def offsets (p:I)(inv:R)(s t:List (Bg I R)):List R:=
 s.flatMap (fun b=>t.map (fun c=>inv*(c p-b p)))
theorem collision (D b c:Bg I R)(p:I)(inv h:R)(cert:inv*D p=1)
 (hit:plus b (times h D)=c):h=inv*(c p-b p):=by
 have atp:=congrFun hit p
 dsimp [plus,times] at atp
 have a:=congrArg (fun y:R=>h*y) cert
 rw [←atp];grind
theorem all_bad_listed (D:Bg I R)(p:I)(inv h:R)(cert:inv*D p=1)
 (s t:List (Bg I R))(b:Bg I R)(hb:b∈s)(c:Bg I R)(hc:c∈t)(hit:plus b (times h D)=c):
 h∈offsets p inv s t:=by
 rw [collision D b c p inv h cert hit]
 apply List.mem_flatMap.mpr;refine ⟨b,hb,?_⟩
 exact List.mem_map.mpr ⟨c,hc,rfl⟩
theorem no_overlap (D:Bg I R)(p:I)(inv h:R)(cert:inv*D p=1)
 (s t:List (Bg I R))(fresh:h∉offsets p inv s t):
 ∀b∈s,∀c∈t,plus b (times h D)≠c:=by
 intro b hb c hc eq;exact fresh (all_bad_listed D p inv h cert s t b hb c hc eq)
theorem cardinal_bound (s t:List (Bg I R))(p:I)(inv:R):
 (offsets p inv s t).length=s.length*t.length:=by
 induction s with
 | nil=>simp [offsets]
 | cons a s ih=>simp [offsets,List.flatMap_cons,List.length_map,List.length_append] at *;rw [Nat.add_mul,Nat.one_mul,←ih];omega
#print axioms no_overlap
end LQG.Kinematics.KS.WeylWord
