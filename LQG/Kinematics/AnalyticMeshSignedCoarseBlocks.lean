import LQG.Kinematics.AnalyticMeshFiniteChartBasis
/-! Ordered, signed, noncommutative *words* for the physical coarse
coordinates, including the inverse of an entire reversed word. Each
coarse word is nonempty and contains each of its fine pixels at most
once. All words are actual products of the finer graph's variables. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R K:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
abbrev SignedWord (K:Type):=List (K×Bool)
def evalWord (A:K→Spin R)(w:SignedWord K):Spin R:=foldWord (fun p=>signed p.2 (A p.1)) w
def flipWord (w:SignedWord K):SignedWord K:=(w.map (fun q=>(q.1,!q.2))).reverse
theorem word_inverse (A:K→Spin R)(w:SignedWord K):evalWord A (flipWord w)=(evalWord A w)⁻¹:=by
 induction w with
 | nil=>simp [evalWord,flipWord,foldWord,inv_unit]
 | cons z zs ih=>
   obtain ⟨k,b⟩:=z
   have decomp:flipWord ((k,b)::zs)=flipWord zs++[(k,!b)]:=by simp [flipWord]
   change foldWord _ (flipWord ((k,b)::zs))=(signed b (A k)*evalWord A zs)⁻¹
   rw [decomp,fold_join];change evalWord A (flipWord zs)*(signed (!b) (A k)*1)=(signed b (A k)*evalWord A zs)⁻¹
   rw [ih,unitR,inv_mul];cases b <;> simp [signed,inv_inv]
theorem keys_flip (w:SignedWord K):(flipWord w).map Prod.fst=(w.map Prod.fst).reverse:=by simp [flipWord,List.map_reverse,List.map_map,Function.comp_def]
def leafSymbol {f:R→V R}{M:List (V R)}(a:Atom f M):(V R→Prop)×Bool:=
 (imageKey a,decide (before (f a.lo) (f a.hi)))
def traceWord {f:R→V R}{M:List (V R)}{l h:R}(T:Tree f M l h):SignedWord (V R→Prop):=(leaves T).map leafSymbol
theorem tree_word {f:R→V R}{M:List (V R)}(A:(V R→Prop)→Spin R){l h:R}(T:Tree f M l h):
 evalWord A (traceWord T)=readTree (fun a=>directedValue A a) T:=by
 induction T with
 | leaf e=>simp only [traceWord,leaves,List.map_cons,List.map_nil,evalWord,foldWord,unitR,readTree]
           unfold leafSymbol signed directedValue;by_cases H:before (f e.lo) (f e.hi) <;> simp [H]
 | join L H li hi=>change evalWord A (((leaves L++leaves H).map leafSymbol))=readTree _ L*readTree _ H
                   rw [List.map_append,evalWord,fold_join];change evalWord A (traceWord L)*evalWord A (traceWord H)=_;rw [li,hi]
def projectedWord {ps:List (Input R)}{D:Chart ps}{M:List (V R)}(inc:∀x∈D.m,x∈M)(o:Occurrence D):SignedWord (V R→Prop):=
 let w:=traceWord (canonTree inc o.carrier)
 if before (o.path.path o.atom.lo) (o.path.path o.atom.hi) then w else flipWord w
theorem projected_word_eval (complete:orderComplete R){ps:List (Input R)}{D:Chart ps}{M:List (V R)}(inc:∀x∈D.m,x∈M)
 (o:Occurrence D)(A:(V R→Prop)→Spin R):
 evalWord A (projectedWord inc o)=projectFine inc (bare M A) o.key:=by
 rw [show projectFine inc (bare M A) o.key=carrierRead (bare M A) o.carrier (canonTree inc o.carrier) from project_at complete inc (bare M A) o.carrier (canonTree inc o.carrier)]
 let T:=canonTree inc o.carrier
 change evalWord A (if before (o.path.path o.atom.lo) (o.path.path o.atom.hi) then traceWord T else flipWord (traceWord T))=
   (if before (o.path.path o.atom.lo) (o.path.path o.atom.hi) then readTree (fun a=>directedValue A a) T else (readTree (fun a=>directedValue A a) T)⁻¹)
 by_cases h:before (o.path.path o.atom.lo) (o.path.path o.atom.hi)
 · simp only [if_pos h];exact tree_word A T
 · simp only [if_neg h,word_inverse];exact congrArg (fun x:Spin R=>x⁻¹) (tree_word A T)
theorem word_key_mem {ps:List (Input R)}{D:Chart ps}{M:List (V R)}(inc:∀x∈D.m,x∈M)(o:Occurrence D)(k:V R→Prop):
 k∈(projectedWord inc o).map Prod.fst ↔ ∃e∈leaves (canonTree inc o.carrier),imageKey e=k:=by
 have desc:(traceWord (canonTree inc o.carrier)).map Prod.fst=(leaves (canonTree inc o.carrier)).map imageKey:=by
   simp [traceWord,leafSymbol,List.map_map,Function.comp_def]
 unfold projectedWord;split
 · rw [desc,List.mem_map]
 · rw [keys_flip,List.mem_reverse,desc,List.mem_map]
theorem word_keys_once {ps:List (Input R)}{D:Chart ps}{M:List (V R)}(inc:∀x∈D.m,x∈M)(o:Occurrence D):
 ((projectedWord inc o).map Prod.fst).Nodup ∧ projectedWord inc o≠[]:=by
 have occ:=distinct_tree_keys o.path.embedded (canonTree inc o.carrier)
 have raw:(traceWord (canonTree inc o.carrier)).map Prod.fst=(leaves (canonTree inc o.carrier)).map imageKey:=by simp [traceWord,leafSymbol,List.map_map,Function.comp_def]
 have lo:=o.atom.direction
 obtain ⟨e,mem,_⟩:=covers (canonTree inc o.carrier) o.atom.lo (show closedRange o.atom.lo o.atom.hi o.atom.lo from ⟨by grind,by grind⟩)
 have used:=(word_key_mem inc o (imageKey e)).2 ⟨e,mem,rfl⟩
 refine ⟨?_,fun no=>by simp [no] at used⟩
 unfold projectedWord;split
 · rwa [raw]
 · rw [keys_flip,raw];exact (List.reverse_perm _).symm.nodup occ
#print axioms projected_word_eval
#print axioms word_keys_once
end LQG.Kinematics.AnalyticMesh
