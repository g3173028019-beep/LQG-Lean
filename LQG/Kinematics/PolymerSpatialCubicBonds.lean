import LQG.Kinematics.PolymerPositiveBondAction
/-! Honest nearest-neighbor cubic geometry: one forward bond in each
direction per cell origin, including the outgoing boundary-layer bond.
Their endpoint markers are physical points, not a fresh independent
edge-label space. The same charge space can carry every resolution. -/
namespace LQG.Kinematics.Polymer.Bond.Cubic
open Lean.Grind
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Axis | x | y | z deriving DecidableEq
def axes : List Axis:=[.x,.y,.z]
abbrev P (R:Type):=R × R × R
def bump (a:R)(p:P R):Axis→P R
 | .x=>(p.1+a,p.2.1,p.2.2)
 | .y=>(p.1,p.2.1+a,p.2.2)
 | .z=>(p.1,p.2.1,p.2.2+a)
def level (p:P R):R:=p.1+p.2.1+p.2.2
def pair (a:R)(x:P R × Axis):P R × P R:=(x.1,bump a x.1 x.2)
def reversePair (e:P R × P R):P R × P R:=(e.2,e.1)
theorem jump (a:R)(p:P R)(s:Axis):level (bump a p s)=level p+a:=by cases s <;> dsimp [level,bump] <;> grind
theorem pair_inj (a:R)(nz:a≠0)(u v:P R × Axis):pair a u=pair a v→u=v:=by
 obtain ⟨p,i⟩:=u;obtain ⟨w,j⟩:=v;intro eq
 have e:p=w:=congrArg Prod.fst eq;subst w;have h:=congrArg Prod.snd eq
 change bump a p i=bump a p j at h
 cases i <;> cases j <;> dsimp [bump] at h <;> grind
theorem level_disj (a b:R)(ha:0<a)(hb:0<b)(ne:a≠b)(x y:P R × Axis):
 pair a x≠pair b y ∧ pair a x≠reversePair (pair b y):=by
 have d (k:R)(p:P R × Axis):level (pair k p).2-level (pair k p).1=k:=by
   dsimp [pair];rw [jump];grind
 constructor
 · intro eq;have u:=d a x;rw [eq,d] at u;grind
 · intro eq;have h:=congrArg (fun e:P R × P R=>level e.2-level e.1) eq
   have E:=d a x;have F:=d b y;change _=level (pair b y).1-level (pair b y).2 at h;grind
theorem forward_ne_reverse (a:R)(pa:0<a)(x y:P R × Axis):pair a x≠reversePair (pair a y):=by
 intro eq;have h:=congrArg (fun e:P R × P R=>level e.2-level e.1) eq
 change level (bump a x.1 x.2)-level x.1=level y.1-level (bump a y.1 y.2) at h
 rw [jump,jump] at h;grind
def cart {A B:Type}(a:List A)(b:List B):List (A×B):=a.flatMap (fun x=>b.map (fun y=>(x,y)))
theorem cart_len {A B:Type}(a:List A)(b:List B):(cart a b).length=a.length*b.length:=by
 apply Window.flat_count;intro x;rw [List.length_map]
theorem cart_nodup {A B:Type}{a:List A}{b:List B}(u:a.Nodup)(v:b.Nodup):(cart a b).Nodup:=by
 apply List.pairwise_flatMap.mpr;constructor
 · intro x _;apply List.Pairwise.map _ _ v;intro s t ne eq;exact ne (congrArg Prod.snd eq)
 · apply u.imp;intro x y xy r hr s hs eq
   obtain ⟨_,_,rfl⟩:=List.mem_map.mp hr;obtain ⟨_,_,rfl⟩:=List.mem_map.mp hs;exact xy (congrArg Prod.fst eq)
def mesh (a:R)(xs:List R):List (P R × P R):=((cart (cart xs (cart xs xs)) axes)).map (pair a)
theorem mesh_count (a:R)(xs:List R):(mesh a xs).length=3*xs.length*xs.length*xs.length:=by
 simp only [mesh,List.length_map,cart_len];change _*3=_;ac_rfl
theorem mesh_nodup (a:R)(nz:a≠0)(xs:List R)(u:xs.Nodup):(mesh a xs).Nodup:=by
 apply List.Pairwise.map _ _ (cart_nodup (cart_nodup u (cart_nodup u u)) (show axes.Nodup by decide))
 intro x y ne e;exact ne (pair_inj a nz x y e)
theorem both_unique (a:R)(pa:0<a)(xs:List R)(u:xs.Nodup):
 (mesh a xs++(mesh a xs).map reversePair).Nodup:=by
 apply List.nodup_append.mpr;have n:=mesh_nodup a (by grind) xs u
 refine ⟨n,?_,?_⟩
 · apply List.Pairwise.map _ _ n;intro e f ne h;apply ne
   exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
 · intro e he f hf
   obtain ⟨α,_,rfl⟩:=List.mem_map.mp he
   obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hf
   obtain ⟨β,_,rfl⟩:=List.mem_map.mp ht
   exact forward_ne_reverse a pa α β
#print axioms mesh_count
#print axioms both_unique
#print axioms level_disj
end LQG.Kinematics.Polymer.Bond.Cubic
