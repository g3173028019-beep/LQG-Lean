import LQG.Kinematics.PolymerChargeOverlap
/-! Finite-measurement shadow on an actual integer lattice of polymer
charges. List all and only the pairs of charges which remain in a finite
box after a prescribed translation. Degenerate and large signed shifts
are included; the overlap is a product, not a continuum Gaussian put
in by hand. -/
namespace LQG.Kinematics.Polymer.Window
open Lean.Grind
def base (h:Int):Int:=if 0≤h then 0 else -h
def win (w:Nat) (x:Int):Prop:=0≤x ∧ x<(w:Int)
def segment (w:Nat) (h:Int):List Int:=
 (List.range (w-h.natAbs)).map (fun i:Nat=>base h+(i:Int))
theorem segments (w:Nat) (h x:Int):x∈segment w h ↔ win w x ∧ win w (x+h):=by
 unfold segment;rw [List.mem_map]
 constructor
 · rintro ⟨i,hi,rfl⟩;have ih:=List.mem_range.mp hi
   cases h with
   | ofNat n=>dsimp [base,win];simp only [Int.ofNat_eq_natCast] at *;omega
   | negSucc n=>dsimp [base,win];omega
 · intro hboth
   refine ⟨(x-base h).toNat,List.mem_range.mpr ?_,?_⟩
   all_goals cases h with
   | ofNat n=>dsimp [base,win] at *;omega
   | negSucc n=>dsimp [base,win] at *;omega
theorem segment_unique (w:Nat) (h:Int):(segment w h).Nodup:=by
 unfold segment;apply List.Pairwise.map _ _ List.nodup_range
 intro a b ne eq;exact ne (by omega)
def box (w:Nat):List Int→List (List Int)
 | []=>[[]]
 | h::hs=>(segment w h).flatMap (fun x=>(box w hs).map (fun xs=>x::xs))
def inside (w:Nat):List Int→List Int→Prop
 | [],[]=>True
 | x::xs,h::hs=>win w x ∧ win w (x+h) ∧ inside w xs hs
 | _,_=>False
theorem box_exact (w:Nat) (hs xs:List Int):xs∈box w hs↔inside w xs hs:=by
 induction hs generalizing xs with
 | nil=>cases xs <;> simp [box,inside]
 | cons h hs ih=>
   cases xs with
   | nil=>simp [box,inside]
   | cons x xs=>
     simp only [box,List.mem_flatMap,List.mem_map,List.cons.injEq,inside]
     constructor
     · rintro ⟨a,ha,b,hb,rfl,rfl⟩;exact ⟨((segments w h a).mp ha).1,((segments w h a).mp ha).2,(ih b).mp hb⟩
     · rintro ⟨a,b,c⟩;exact ⟨x,(segments w h x).mpr ⟨a,b⟩,xs,(ih xs).mpr c,rfl,rfl⟩
def choices (w:Nat):List Int→Nat
 | []=>1 | h::hs=>(w-h.natAbs)*choices w hs
theorem flat_count {A B:Type} (l:List A) (f:A→List B) (n:Nat) (same:∀a,(f a).length=n):
 (l.flatMap f).length=l.length*n:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.flatMap_cons,List.length_append,same,ih,List.length_cons,Nat.add_mul,Nat.one_mul];omega
theorem box_count (w:Nat) (hs:List Int):(box w hs).length=choices w hs:=by
 induction hs with
 | nil=>rfl
 | cons h hs ih=>
   unfold box choices;rw [flat_count _ _ (choices w hs) (fun _=>by rw [List.length_map,ih])]
   simp [segment]
theorem same_dimension {w:Nat} {h x:List Int} (a:x∈box w h):x.length=h.length:=by
 have s:inside w x h:=(box_exact w h x).mp a
 clear a;induction h generalizing x with
 | nil=>cases x <;> simp [inside] at * 
 | cons b bs ih=>
   cases x with
   | nil=>exact False.elim s
   | cons k ks=>change win w k ∧ win w (k+b) ∧ inside w ks bs at s
                simp [ih s.2.2]
#print axioms segments
#print axioms box_count
end LQG.Kinematics.Polymer.Window
