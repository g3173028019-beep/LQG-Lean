import LQG.Geometry.FluxWeightRecovery
/-! Exact factorial moments of the matching counts when the magnetic
packet consists of two spinor rays. Sites retain distinct labels; only
their rays are reduced to Bool. The selected positions need not be contiguous
in their original vertex ordering. -/
namespace LQG.Geometry.TwoBundleMatchingCounts
open LQG.Geometry.PacketRelabeling LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.ObservableMarkedPaths LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.RayMultiplicity LQG.Geometry.CoherentMatchingMultilinear
open LQG.Geometry.TwoRayCoherentIntertwiner
variable {A:Type} [DecidableEq A]
def cnt (tag:A→Bool) (s:List A) (b:Bool) := (s.map tag).count b
def gate (tag:A→Bool) (p q:A) : Int := if tag p=tag q then 0 else 1
def mask (tag:A→Bool) : List (A×A)→Int
  | []=>1
  | p::t=>gate tag p.1 p.2*mask tag t
def fall (n:Nat) : Nat→Int
  | 0=>1
  | k+1=>(n:Int)*fall (n-1) k
termination_by k => k

theorem indicators (tag:A→Bool) (p:A) (s:List A) :
    (s.map (gate tag p)).sum=(cnt tag s (!tag p):Int) := by
  induction s with
  | nil => simp [cnt]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases hp:tag p <;> cases ha:tag a <;> simp [gate,cnt,hp,ha] <;> grind

theorem cross_count (tag:A→Bool) (s:List A) :
    ((pairs s).map (fun j=>gate tag j.1 j.2.1)).sum=(cnt tag s true:Int)*(cnt tag s false:Int) := by
  induction s with
  | nil => simp [pairs,cnt]
  | cons p t ih =>
    have hy:((holesG t).map (fun j=>gate tag p j.1))=t.map (gate tag p) := by
      simpa only [List.map_map,Function.comp_def] using congrArg (List.map (gate tag p)) (slots t)
    simp only [pairs,List.map_append,List.map_map,Function.comp_def,add_lists,hy,indicators,ih]
    cases hp:tag p <;> simp [cnt,hp];all_goals grind

theorem removed (tag:A→Bool) (s:List A) (j:A×A×List A) (hm:j∈pairs s) (h:tag j.1≠tag j.2.1) (b:Bool) :
    cnt tag s b=cnt tag j.2.2 b+1 := by
  have hh:=((pairs_perm s j hm).map tag).count_eq b
  cases b <;> cases x:tag j.1 <;> cases y:tag j.2.1 <;> simp [cnt,x,y] at * <;> omega

theorem mask_snoc (tag:A→Bool) (s:List (A×A)) (p q:A) :
    mask tag (s++[(p,q)])=gate tag p q*mask tag s := by
  induction s with
  | nil => simp [mask]
  | cons a t ih => simp [mask,ih];grind

theorem ordered_count (k:Nat) (tag:A→Bool) (s:List A) :
    ((paths k s).map (fun w=>mask tag w.1)).sum=fall (cnt tag s true) k*fall (cnt tag s false) k := by
  induction k generalizing s with
  | zero => simp [paths,mask,fall]
  | succ k ih =>
    simp only [paths,sum_flat,List.map_map,Function.comp_def,mask_snoc,sum_out_factor,ih]
    let c:=fall (cnt tag s true-1) k*fall (cnt tag s false-1) k
    have he:(pairs s).map (fun j=>gate tag j.1 j.2.1 * (fall (cnt tag j.2.2 true) k*fall (cnt tag j.2.2 false) k))=
        (pairs s).map (fun j=>c*gate tag j.1 j.2.1) := by
      apply List.map_congr_left;intro j hj
      by_cases hc:tag j.1=tag j.2.1
      · simp [gate,hc]
      · have h1:=removed tag s j hj hc true;have h2:=removed tag s j hj hc false
        simp [c,h1,h2];grind
    rw [he,sum_out_factor,cross_count];simp only [c,fall];grind

#print axioms ordered_count
end LQG.Geometry.TwoBundleMatchingCounts
