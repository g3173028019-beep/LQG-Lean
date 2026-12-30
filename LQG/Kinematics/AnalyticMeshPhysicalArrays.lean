import LQG.Kinematics.AnalyticMeshHaarGateCompiler
/-! Independent coordinate rows are indexed by actual chart slots,
not anonymous equal-sized vectors. The no-copy circuit survives a
physical relabelling, including quotienting duplicate presentations.
The list realization below is injective and handles the empty graph. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.HaarCircuit
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {R K O J G:Type} [Field R]
attribute [local instance] Classical.propDecidable
def flat {G:Type}: (n:Nat)→Tuple G n→List G
 | 0,_=>[] | n+1,x=>x.1::flat n x.2
theorem flat_pack (A:K→G)(ks:List K):flat ks.length (pack A ks)=ks.map A:=by
 induction ks with
 | nil=>rfl
 | cons x xs ih=>simp only [List.length_cons,pack,flat,List.map_cons,ih]
theorem flat_injective (n:Nat)(x y:Tuple G n)(e:flat n x=flat n y):x=y:=by
 induction n with
 | zero=>cases x;cases y;rfl
 | succ n ih=>
   obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y;obtain ⟨h,t⟩:=List.cons.inj e
   exact Prod.ext h (ih _ _ t)
def alignGate {a b n m:Nat}(p:Gate a b)(ha:a=n)(hb:b=m):Gate n m:=ha ▸ hb ▸ p
theorem aligned_run {a b n m:Nat}(p:Gate a b)(ha:a=n)(hb:b=m)(old:Tuple (Spin R) a)(x:Tuple (Spin R) n)
 (same:flat n x=flat a old):flat m (run (alignGate p ha hb) x)=flat b (run p old):=by
 subst n;subst m;have e:=flat_injective a x old same;subst x;rfl
theorem labelled_compile (pool:List O)(label:O→K)(rows:List J)(word:J→SignedWord K)
 (legal:legalWords (rows.map word))(available:∀k∈allKeys (rows.map word),k∈pool.map label):
 ∃p:Gate pool.length rows.length,∀A:K→Spin R,run p (pack (fun o=>A (label o)) pool)=pack (fun j=>evalWord A (word j)) rows:=by
 obtain ⟨q,ok⟩:=compile (R:=R) (pool.map label) (rows.map word) legal available
 have a:(pool.map label).length=pool.length:=by simp
 have b:(rows.map word).length=rows.length:=by simp
 refine ⟨alignGate q a b,?_⟩;intro A;apply flat_injective
 have input:flat pool.length (pack (fun o=>A (label o)) pool)=flat (pool.map label).length (pack A (pool.map label)):=by
   simp [flat_pack,List.map_map,Function.comp_def]
 rw [aligned_run q a b _ _ input,ok];simp [flat_pack,List.map_map,Function.comp_def]
def fill (label:O→K)(default:G):(ks:List O)→Tuple G ks.length→K→G
 | [],_,_=>default
 | x::xs,data,k=>if k=label x then data.1 else fill label default xs data.2 k
theorem fill_pack {default:G}(label:O→K)(ks:List O)(A:K→G)(k:K)(h:k∈ks.map label):
 fill label default ks (pack (fun o=>A (label o)) ks) k=A k:=by
 induction ks with
 | nil=>simp at h
 | cons a as ih=>
   by_cases e:k=label a
   · simp [fill,pack,e]
   · exact (if_neg e).trans (ih ((List.mem_cons.mp h).resolve_left e))
theorem pack_on {V:Type}(ks:List V)(A B:V→G)(on:∀v∈ks,A v=B v):pack A ks=pack B ks:=by
 induction ks with
 | nil=>rfl
 | cons v vs ih=>
   change (A v,pack A vs)=(B v,pack B vs)
   exact Prod.ext (on _ List.mem_cons_self) (ih (fun t ht=>on t (List.mem_cons.mpr (.inr ht))))
theorem fill_realizes (label:O→K)(ks:List O)(distinct:(ks.map label).Nodup)(default:G)(z:Tuple G ks.length):
 pack (fun x=>fill label default ks z (label x)) ks=z:=by
 induction ks with
 | nil=>cases z;rfl
 | cons a as ih=>
   obtain ⟨h,tail⟩:=List.nodup_cons.mp distinct
   obtain ⟨x,xs⟩:=z;apply Prod.ext
   · simp [pack,fill]
   · change pack (fun p=>fill label default (a::as) (x,xs) (label p)) as=xs
     apply Eq.trans _ (ih tail xs);apply pack_on;intro p mem
     have ne:label p≠label a:=fun e=>h (List.mem_map.mpr ⟨p,mem,e⟩)
     simp only [fill,if_neg ne]
#print axioms labelled_compile
#print axioms fill_realizes
end LQG.Kinematics.AnalyticMesh.HaarCircuit
