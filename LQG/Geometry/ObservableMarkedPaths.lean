import LQG.Geometry.MarkedMagneticRead
/-! Full ordered disjoint pair expansion for the *same* physical magnetic
operator used by the Casimir Newton recurrence. All omissions and genuine
permutations of the input slots are proved from the enumeration. -/
namespace LQG.Geometry.ObservableMarkedPaths
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectivePairShift
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.PacketRelabeling
open LQG.Geometry.CoherentMatchingMultilinear LQG.Geometry.CoherentMatchingTensor
variable {A R:Type} [DecidableEq A] [CommRing R]

def paths : Nat→List A→List (List (A×A)×List A)
  | 0,v=>[([],v)]
  | k+1,v=>(pairs v).flatMap (fun j=>(paths k j.2.2).map (fun w=>(w.1++[(j.1,j.2.1)],w.2)))

theorem label_snoc (t:List (A×A)) (a b:A) : labels (t++[(a,b)])=labels t++[a,b] := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [labels,ih]
theorem op_snoc (t:List (A×A)) (a b:A) (f:Wf A R) :
    markedOp (t++[(a,b)]) f=anti a b (markedOp t f) := by
  induction t generalizing f with
  | nil => rfl
  | cons x t ih => simp [markedOp,ih]

theorem path_info (k:Nat) (v:List A) (w:List (A×A)×List A) (hw:w∈paths k v) :
    w.1.length=k ∧ v.Perm (labels w.1++w.2) := by
  induction k generalizing v w with
  | zero =>
    simp only [paths,List.mem_singleton] at hw;subst w;simp [labels]
  | succ k ih =>
    simp only [paths,List.mem_flatMap,List.mem_map] at hw
    obtain ⟨j,hj,x,hx,rfl⟩:=hw
    have hh:=ih j.2.2 x hx
    have hp:=pairs_perm v j hj
    constructor
    · simp [hh.1]
    · simp only [label_snoc,List.append_assoc,List.cons_append,List.nil_append]
      apply hp.trans
      apply (List.Perm.cons _ (List.Perm.cons _ hh.2)).trans
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁:=[j.1,j.2.1]) (l₂:=labels x.1)).append_right x.2

theorem sum_flat {T U:Type} (v:List T) (g:T→List U) (f:U→R) :
    ((v.flatMap g).map f).sum=(v.map (fun z=>((g z).map f).sum)).sum := by
  induction v with
  | nil => rfl
  | cons h t ih => simp only [List.flatMap_cons,List.map_append,add_lists,ih,List.map_cons,List.sum_cons]

theorem M_expansion (k:Nat) (v:List A) (f:Wf A R) (s:Config A) :
    M k v f s=((paths k v).map (fun w=>markedOp w.1 f s)).sum := by
  induction k generalizing v s with
  | zero => simp [M,paths,markedOp];grind
  | succ k ih =>
    have hf (t:List A):M k t f=fun z=>((paths k t).map (fun w=>markedOp w.1 f z)).sum := funext (ih t)
    simp only [M,paths,sum_flat,List.map_map,Function.comp_def,op_snoc,hf,anti_many]

theorem full_add (n:Nat) (g:List A) (u:A→Spinor R) (f h:Wf A R) :
    fullRead n g u (fun s=>f s+h s)=fullRead n g u f+fullRead n g u h := by
  have he:(fun s=>1*f s+1*h s)=fun s=>f s+h s := by funext s;grind
  have h':=full_linear n g u 1 1 f h;rw [he] at h';grind
theorem full_many {T:Type} (n:Nat) (g:List A) (u:A→Spinor R) (v:List T) (f:T→Wf A R) :
    fullRead n g u (fun s=>(v.map (fun i=>f i s)).sum)=(v.map (fun i=>fullRead n g u (f i))).sum := by
  induction v with
  | nil =>
    have h:=full_sub n g u (fun _=>0) (fun _=>0)
    have he:(fun _s:Config A=>(0:R)-0)=(fun _=>0) := by funext z;grind
    rw [he] at h;simp;grind
  | cons h t ih => simp only [List.map_cons,List.sum_cons,full_add,ih]
#print axioms path_info
#print axioms M_expansion
end LQG.Geometry.ObservableMarkedPaths
