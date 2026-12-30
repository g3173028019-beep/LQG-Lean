import LQG.Kinematics.ALElectricChargeOptimalPairing
/-! Graded optimal pairing on a flat torus. Unlike ungraded matching,
removing a self-loop must retain its Z2^3 winding. The ledger below
constructs a disjoint charged matching AND residual closed winding,
never increasing cost. In a translation-invariant metric residual
winding can be absorbed into any retained open strand. -/
namespace LQG.Kinematics.ElectricDeckPairing
open Lean.Grind
open LQG.Kinematics.ElectricTJoin (bd cap splice oriented)
abbrev D:=Fin 3→Bool
def z:D:=fun _=>false
def add (p q:D):D:=fun i=>(p i).xor (q i)
theorem assoc (p q r:D):add (add p q) r=add p (add q r):=by
 funext i;dsimp [add];simp [Bool.xor_assoc]
theorem exch (p q r:D):add p (add q r)=add q (add p r):=by
 funext i;dsimp [add];simp [Bool.xor_left_comm]
theorem zleft (p:D):add z p=p:=by funext i;dsimp [z,add];cases p i <;>rfl
variable {V R:Type} [DecidableEq V]
structure E (V:Type) where
 s:V
 t:V
 p:D
def endpoints (e:E V):V×V:=(e.s,e.t)
def link (f:Bool)(a b:V)(p:D):E V:=if f then ⟨b,a,p⟩ else ⟨a,b,p⟩
theorem ends_link (f:Bool)(a b:V)(p:D):
 endpoints (link f a b p)=LQG.Kinematics.ElectricTJoin.turn f a b:=by cases f <;>rfl
theorem tag_link (f:Bool)(a b:V)(p:D):(link f a b p).p=p:=by cases f <;>rfl
def total:List (E V)→D | []=>z | e::es=>add e.p (total es)
theorem perm_tot {x y:List (E V)}(h:x.Perm y):total x=total y:=by
 induction h with
 | nil=>rfl
 | cons p h ih=>simp only [total,ih]
 | swap p q tail=>exact exch ..
 | trans h k u v=>exact u.trans v
/-- Proper disjoint endpoints, with arbitrary deck labels permitted. -/
def Mat (es:List (E V)):Prop:=
 (∀a p tail,¬es.Perm (⟨a,a,p⟩::tail)) ∧
 (∀a b c p q f g tail,¬es.Perm (link f a b p::link g b c q::tail))
variable [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def cost (d:V→V→D→R):List (E V)→R
 | []=>0 | e::es=>d e.s e.t e.p+cost d es
theorem perm_cost (d:V→V→D→R){x y:List (E V)}(h:x.Perm y):cost d x=cost d y:=by
 induction h with
 | nil=>rfl
 | cons p h ih=>simp only [cost,ih]
 | swap p q tail=>dsimp [cost];grind
 | trans h k u v=>exact u.trans v
theorem link_cost (d:V→V→D→R)(sy:∀a b p,d a b p=d b a p)(a b:V)(f:Bool)(p:D):
 d (link f a b p).s (link f a b p).t (link f a b p).p=d a b p:=by
 cases f <;>simp only [link] <;>first | rfl | exact sy b a p
structure FlatDist (V R:Type)[LE R][Add R][Zero R] where
 d:V→V→D→R
 norm:D→R
 symm:∀a b p,d a b p=d b a p
 based:∀a p,d a a p=norm p
 trivial:norm z=0
 closed:∀p q,norm (add p q)≤norm p+norm q
 triangle:∀a b c p q,d a c (add p q)≤d a b p+d b c q
 absorb:∀a b p q,d a b (add p q)≤norm p+d a b q
theorem graded_aux (M:FlatDist V R)(N:Nat):∀xs:List (E V),xs.length=N→
 ∃(ms:List (E V))(p:D),Mat ms ∧
 (∀v,bd (ms.map endpoints) v=bd (xs.map endpoints) v) ∧
 add p (total ms)=total xs ∧ M.norm p+cost M.d ms≤cost M.d xs:=by
 induction N using Nat.strongRecOn with
 | ind N ih=>
   intro xs hn
   by_cases looped:∃a p tail,xs.Perm (⟨a,a,p⟩::tail)
   · obtain ⟨a,p,tail,per⟩:=looped
     have l:=per.length_eq;rw [List.length_cons,hn] at l
     obtain ⟨ms,q,mat,hb,ht,hk⟩:=ih tail.length (by omega) tail rfl
     refine ⟨ms,add p q,mat,?_,?_,?_⟩
     · intro v;rw [hb]
       rw [LQG.Kinematics.ElectricTJoin.perm_bd (per.map endpoints),List.map_cons]
       exact (cap a v _).symm
     · rw [perm_tot per,total,assoc,ht]
     · rw [perm_cost M.d per,cost,M.based]
       have ck:=M.closed p q;grind
   by_cases joined:∃a b c p q f g tail,xs.Perm (link f a b p::link g b c q::tail)
   · obtain ⟨a,b,c,p,q,f,g,tail,per⟩:=joined
     have l:=per.length_eq;simp only [List.length_cons,hn] at l
     let ys:List (E V):=⟨a,c,add p q⟩::tail
     have short:ys.length<N:=by dsimp [ys];omega
     obtain ⟨ms,r,mat,hb,ht,hk⟩:=ih ys.length short ys rfl
     refine ⟨ms,r,mat,?_,?_,?_⟩
     · intro v;rw [hb,LQG.Kinematics.ElectricTJoin.perm_bd (per.map endpoints)]
       simp only [ys,List.map_cons,ends_link]
       exact (splice a b c v f g _).symm
     · rw [ht,perm_tot per];simp only [ys,total,tag_link,assoc]
     · rw [perm_cost M.d per];simp only [cost,link_cost M.d M.symm]
       change M.norm r+cost M.d ms≤M.d a c (add p q)+cost M.d tail at hk
       have tr:=M.triangle a b c p q;grind
   refine ⟨xs,z,⟨fun a p l h=>looped ⟨a,p,l,h⟩,fun a b c p q f g l h=>
     joined ⟨a,b,c,p,q,f,g,l,h⟩⟩,fun _=>rfl,zleft _,?_⟩
   rw [M.trivial];grind
theorem wind_and_charges (M:FlatDist V R)(xs:List (E V)):
 ∃(ms:List (E V))(p:D),Mat ms ∧
 (∀v,bd (ms.map endpoints) v=bd (xs.map endpoints) v) ∧
 add p (total ms)=total xs ∧ M.norm p+cost M.d ms≤cost M.d xs:=
 graded_aux M xs.length xs rfl
theorem absorb_into_first (M:FlatDist V R)(a b:V)(p q:D)(es:List (E V)):
 total (⟨a,b,add p q⟩::es)=add p (total (⟨a,b,q⟩::es)) ∧
 cost M.d (⟨a,b,add p q⟩::es)≤M.norm p+cost M.d (⟨a,b,q⟩::es):=by
 constructor
 · exact assoc p q (total es)
 · dsimp [cost];have bound:=M.absorb a b p q;grind
#print axioms wind_and_charges
#print axioms absorb_into_first
end LQG.Kinematics.ElectricDeckPairing
