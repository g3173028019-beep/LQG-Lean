import LQG.Kinematics.MatterDetourNonclosable
/-! Orbit/stabilizer rigging on the genuine integer-parameter subgroup
of the endpoint-fixing detour shears. Two finite packets have only finitely
many translations with any overlap: these shifts are constructed, duplicates
are removed, and the sum equals a rank-one positive Hermitian form. -/
namespace LQG.Kinematics.Matter.Detours.Rig
open Lean.Grind
variable {K:Type} [CommRing K]
def fold {T:Type} : List T→(T→K)→K
 | [],_=>0 | a::l,f=>f a+fold l f
theorem fold_add {T:Type} (l:List T) (f g:T→K):
 fold l (fun t=>f t+g t)=fold l f+fold l g:=by
 induction l with
 | nil=>dsimp [fold];grind
 | cons a l ih=>dsimp [fold];rw [ih];grind
theorem fold_nil {T:Type} (l:List T):fold l (fun _=>(0:K))=0:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>dsimp [fold];rw [ih];grind
theorem fold_mul {T:Type} (l:List T) (a:K) (f:T→K):
 fold l (fun t=>a*f t)=a*fold l f:=by
 induction l with
 | nil=>dsimp [fold];grind
 | cons b l ih=>dsimp [fold];rw [ih];grind
theorem exchange {A B:Type} (p:List A) (q:List B) (f:A→B→K):
 fold p (fun a=>fold q (f a))=fold q (fun b=>fold p (fun a=>f a b)):=by
 induction p with
 | nil=>dsimp [fold];rw [fold_nil]
 | cons a p ih=>dsimp [fold];rw [fold_add,ih]
theorem congr_fold {A:Type} (l:List A) (f g:A→K) (h:∀x∈l,f x=g x):fold l f=fold l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>dsimp [fold];rw [h a (by simp),ih (fun x hx=>h x (by simp [hx]))]

def dedup:List Int→List Int
 | []=>[] | h::t=>if h∈t then dedup t else h::dedup t
theorem dedup_mem (l:List Int) (i:Int):i∈dedup l↔i∈l:=by
 induction l with
 | nil=>simp [dedup]
 | cons a l ih=>by_cases h:a∈l <;> simp [dedup,h,ih] <;> grind
theorem uniq (l:List Int):(dedup l).Nodup:=by
 induction l with
 | nil=>decide
 | cons a l ih=>by_cases h:a∈l <;> simp [dedup,h,ih,dedup_mem]
def shifts (p q:List (Int×K)):List Int:=dedup (p.flatMap (fun a=>q.map (fun b=>a.1-b.1)))
theorem covered {p q:List (Int×K)} {a b:Int×K} (ha:a∈p) (hb:b∈q):
 a.1-b.1∈shifts p q:=by
 apply (dedup_mem _ _).mpr;exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
theorem sum_spike (l:List Int) (h:l.Nodup) (i:Int) (v:K):
 fold l (fun t=>if t=i then v else 0)=if i∈l then v else 0:=by
 induction l with
 | nil=>simp [fold]
 | cons a l ih=>
   have g:=List.nodup_cons.mp h
   by_cases e:a=i
   · subst a;simp [fold,ih g.2,g.1] <;> grind
   · simp [fold,ih g.2,e,Ne.symm e] <;> grind

variable (s:Scalars K)
def ov (t:Int) (a b:Int×K):K:=if t=a.1-b.1 then 2*s.bar a.2*b.2 else 0
def kinematical (t:Int) (p q:List (Int×K)):K:=
 fold p (fun a=>fold q (fun b=>ov s t a b))
def mass (p:List (Int×K)):K:=fold p Prod.snd
theorem fold_conj (p:List (Int×K)):s.bar (mass p)=fold p (fun a=>s.bar a.2):=by
 induction p with
 | nil=>exact s.zero
 | cons a p ih=>change s.bar (a.2+mass p)=s.bar a.2+_;rw [s.add,ih]
theorem rig_inner (p q:List (Int×K)):
 fold (shifts p q) (fun t=>kinematical s t p q)=2*s.bar (mass p)*mass q:=by
 unfold kinematical;rw [exchange]
 have inside (a:Int×K) (ha:a∈p):
   fold (shifts p q) (fun t=>fold q (fun b=>ov s t a b))=2*s.bar a.2*mass q:=by
   rw [exchange];unfold ov
   have e (b:Int×K) (hb:b∈q):fold (shifts p q) (fun t=>if t=a.1-b.1 then 2*s.bar a.2*b.2 else 0)=
      (2*s.bar a.2)*b.2:=by rw [sum_spike (shifts p q) (show (shifts p q).Nodup from uniq _)];simp [covered ha hb]
   rw [congr_fold _ _ _ e,fold_mul];rfl
 rw [congr_fold _ _ _ inside,fold_conj]
 have h (a:Int×K):2*s.bar a.2*mass q=(2*mass q)*s.bar a.2:=by grind
 rw [congr_fold _ _ _ (fun a _=>h a),fold_mul];grind
/-- Thus the invariant finite shear-orbit rigging is determined by one
amplitude. The linkless target is a singleton orbit; one must quotient
its entire stabilizer, not sum a new copy of that same state per shift. -/
theorem descend (p q:List (Int×K)) (h:mass p=mass q):2*mass p=2*mass q:=by rw [h]
#print axioms rig_inner
end LQG.Kinematics.Matter.Detours.Rig
