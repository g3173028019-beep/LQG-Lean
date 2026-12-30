import LQG.Kinematics.AnalyticMeshGeometricOrder
/-! Canonical *ordered* fine link list independent of the order in which
physical marks were inserted. Identical endpoint sets need not be taken
as an extra graph-compatibility axiom. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {P R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem atom_ext {f:R→P}{m:List P}{a b:Atom f m}(l:a.lo=b.lo)(u:a.hi=b.hi):a=b:=by
 cases a;cases b;simp_all
theorem same_atom {f:R→P}{m:List P}(a b:Atom f m){t:R}(aI:openRange a.lo a.hi t)(bI:closedRange b.lo b.hi t):a=b:=by
 have bi:=hit_interior a b aI bI rfl
 obtain ⟨al,ah⟩:=aI;obtain ⟨bl,bh⟩:=bi;apply atom_ext
 · by_cases x:a.lo<b.lo
   · exact False.elim (a.free b.lo ⟨x,by grind⟩ b.left)
   · by_cases e:a.lo=b.lo;exact e
     exact False.elim (b.free a.lo ⟨by grind,by grind⟩ a.left)
 · by_cases x:a.hi<b.hi
   · exact False.elim (b.free a.hi ⟨by grind,x⟩ a.right)
   · by_cases e:a.hi=b.hi;exact e
     exact False.elim (a.free b.hi ⟨by grind,by grind⟩ b.right)
theorem order_leaves {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):
 (leaves T).Pairwise (fun a b=>a.lo<b.lo):=by
 induction T with
 | leaf a=>simp [leaves]
 | join L H il ih=>
   apply List.pairwise_append.mpr;refine ⟨il,ih,?_⟩;intro a ha b hb
   have x:=(bounds_tree L a ha).2;have y:=(bounds_tree H b hb).1;have d:=a.direction;grind
theorem ordered_list_ext {A:Type}(k:A→R)(xs ys:List A)
 (left:xs.Pairwise (fun a b=>k a<k b))(right:ys.Pairwise (fun a b=>k a<k b))
 (same:∀a,a∈xs ↔ a∈ys):xs=ys:=by
 induction xs generalizing ys with
 | nil=>
   cases ys with
   | nil=>rfl
   | cons b bs=>exact False.elim (List.not_mem_nil ((same b).2 List.mem_cons_self))
 | cons a xs ih=>
   cases ys with
   | nil=>exact False.elim (List.not_mem_nil ((same a).1 List.mem_cons_self))
   | cons b ys=>
     obtain ⟨la,ls⟩:=List.pairwise_cons.mp left;obtain ⟨rb,rs⟩:=List.pairwise_cons.mp right
     have id:a=b:=by
       by_cases ab:a=b;exact ab
       have x:=((List.mem_cons.mp ((same b).2 List.mem_cons_self)).resolve_left (Ne.symm ab))
       have y:=((List.mem_cons.mp ((same a).1 List.mem_cons_self)).resolve_left ab)
       have q:=la b x;have r:=rb a y;grind
     subst b;congr 1;apply ih _ ls rs;intro z;constructor
     · intro h;have d:=la z h;have nz:z≠a:=by intro e;subst z;grind
       exact (List.mem_cons.mp ((same z).1 (List.mem_cons.mpr (.inr h)))).resolve_left nz
     · intro h;have d:=rb z h;have nz:z≠a:=by intro e;subst z;grind
       exact (List.mem_cons.mp ((same z).2 (List.mem_cons.mpr (.inr h)))).resolve_left nz
theorem transfer_leaf {f:R→P}{m:List P}{l h:R}(T U:Tree f m l h)(a:Atom f m)(member:a∈leaves T):a∈leaves U:=by
 obtain ⟨t,i⟩:=midpoint_inside a.lo a.hi a.direction
 obtain ⟨al,au⟩:=bounds_tree T a member
 have global:closedRange l h t:=by obtain ⟨p,q⟩:=i;constructor <;> grind
 obtain ⟨b,minB,nearB⟩:=covers U t global;exact (same_atom a b i nearB).symm ▸ minB
theorem unique_leaves {f:R→P}{m:List P}{l h:R}(T U:Tree f m l h):leaves T=leaves U:=
 ordered_list_ext Atom.lo (leaves T) (leaves U) (order_leaves T) (order_leaves U)
   (fun a=>⟨transfer_leaf T U a,transfer_leaf U T a⟩)
def foldWord {A:Type}(v:A→Spin R):List A→Spin R
 | []=>1 | x::xs=>v x*foldWord v xs
theorem fold_join {A:Type}(v:A→Spin R)(a b:List A):foldWord v (a++b)=foldWord v a*foldWord v b:=by
 induction a with
 | nil=>simp [foldWord,unitL]
 | cons h t ih=>simp only [List.cons_append,foldWord,ih,assoc]
theorem actual_word {f:R→V R}{m:List (V R)}(v:Atom f m→Spin R){l h:R}(T:Tree f m l h):readTree v T=foldWord v (leaves T):=by
 induction T with
 | leaf a=>simp [readTree,leaves,foldWord,unitR]
 | join A B a b=>simp only [readTree,leaves,fold_join,a,b]
theorem unique_transport {f:R→V R}{m:List (V R)}(v:Atom f m→Spin R){l h:R}(T U:Tree f m l h):readTree v T=readTree v U:=by
 rw [actual_word,actual_word,unique_leaves T U]
#print axioms unique_leaves
#print axioms unique_transport
end LQG.Kinematics.AnalyticMesh
