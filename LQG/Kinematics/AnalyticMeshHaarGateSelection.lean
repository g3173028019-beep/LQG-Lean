import LQG.Kinematics.AnalyticMeshCorrelatedCylinderChart
/-! A finite reversible/discard Haar-coordinate circuit for extracting
any distinct marked coordinates from a larger graph. Its primitives
are permutation, deletion, SU(2) inversion, multiplication of two
independent links, composition, and carrying unused coordinates. There
is deliberately *no copy gate*. -/
namespace LQG.Kinematics.AnalyticMesh.HaarCircuit
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {R K:Type} [Field R]
def Tuple (G:Type):Nat→Type
 | 0=>Unit | n+1=>G×Tuple G n
inductive Gate:Nat→Nat→Type
 | id (n:Nat):Gate n n
 | drop (n:Nat):Gate n 0
 | invert (n:Nat):Gate (n+1) (n+1)
 | swap (n:Nat):Gate (n+2) (n+2)
 | merge (n:Nat):Gate (n+2) (n+1)
 | under {n m:Nat}:Gate n m→Gate (n+1) (m+1)
 | chain {a b c:Nat}:Gate a b→Gate b c→Gate a c
def run {n m:Nat}:Gate n m→Tuple (Spin R) n→Tuple (Spin R) m
 | .id _,x=>x
 | .drop _,_=>()
 | .invert _,x=>(x.1⁻¹,x.2)
 | .swap _,x=>(x.2.1,(x.1,x.2.2))
 | .merge _,x=>(x.1*x.2.1,x.2.2)
 | .under p,x=>(x.1,run p x.2)
 | .chain p q,x=>run q (run p x)
def pack {K G:Type}(A:K→G):(l:List K)→Tuple G l.length
 | []=>() | x::xs=>(A x,pack A xs)
inductive Chosen (x:K):List K→List K→Type
 | first (xs:List K):Chosen x (x::xs) xs
 | later (y:K){xs rest:List K}:Chosen x xs rest→Chosen x (y::xs) (y::rest)
theorem choose_slot (x:K)(ls:List K)(mem:x∈ls):∃rest,Nonempty (Chosen x ls rest):=by
 induction ls with
 | nil=>simp at mem
 | cons a as ih=>
   rcases List.mem_cons.mp mem with e|q
   · subst a;exact ⟨as,⟨.first as⟩⟩
   · obtain ⟨rs,⟨p⟩⟩:=ih q;exact ⟨a::rs,⟨.later a p⟩⟩
theorem Chosen.keeps {x:K}{ls rs:List K}(c:Chosen x ls rs)(y:K)(n:y≠x)(m:y∈ls):y∈rs:=by
 induction c with
 | first xs=>exact (List.mem_cons.mp m).resolve_left n
 | later z p ih=>
   rcases List.mem_cons.mp m with r|s
   · exact List.mem_cons.mpr (.inl r)
   · exact List.mem_cons.mpr (.inr (ih s))
def Chosen.circuit {x:K}{ls rs:List K}:Chosen x ls rs→Gate ls.length (rs.length+1)
 | .first xs=>.id _
 | .later _ q=>.chain (.under q.circuit) (.swap _)
theorem Chosen.moves {x:K}{ls rs:List K}(c:Chosen x ls rs)(A:K→Spin R):
 run c.circuit (pack A ls)=(A x,pack A rs):=by
 induction c with
 | first xs=>rfl
 | later z p ih=>simp only [circuit,run,pack,ih] <;> rfl
theorem select_circuit (ls target:List K)(noDup:target.Nodup)(sub:∀x∈target,x∈ls):
 ∃p:Gate ls.length target.length,∀A:K→Spin R,run p (pack A ls)=pack A target:=by
 induction target generalizing ls with
 | nil=>exact ⟨.drop _,fun _=>rfl⟩
 | cons a as ih=>
   obtain ⟨rs,⟨c⟩⟩:=choose_slot a ls (sub _ List.mem_cons_self)
   obtain ⟨absent,tail⟩:=List.nodup_cons.mp noDup
   obtain ⟨p,good⟩:=ih rs tail (fun x hx=>c.keeps x (fun e=>absent (e ▸ hx)) (sub _ (List.mem_cons.mpr (.inr hx))))
   exact ⟨.chain c.circuit (.under p),fun A=>by simp only [run,c.moves,good,pack] <;> rfl⟩
#print axioms select_circuit
end LQG.Kinematics.AnalyticMesh.HaarCircuit
