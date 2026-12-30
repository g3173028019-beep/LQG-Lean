import LQG.Kinematics.AnalyticMeshHaarGateSelection
/-! Compile every geometrically legal list of coarse link words into
a concrete finite Haar-preserving circuit, including arbitrary signs,
order, and unused coordinates. Equality of the evaluated coarse and
compiled fine transports is pointwise, not a distributional postulate. -/
namespace LQG.Kinematics.AnalyticMesh.HaarCircuit
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R K:Type} [Field R]
def turn (b:Bool)(n:Nat):Gate (n+1) (n+1):=if b then .id _ else .invert _
theorem turns (b:Bool)(g:Spin R){n:Nat}(xs:Tuple (Spin R) n):
 run (turn b n) (g,xs)=(signed b g,xs):=by cases b <;> rfl
def keys (w:SignedWord K):List K:=w.map Prod.fst
def allKeys (ws:List (SignedWord K)):List K:=ws.flatMap keys
theorem gather (a:K×Bool)(xs:SignedWord K)(tail:List K):
 ∃p:Gate ((keys (a::xs)++tail).length) (tail.length+1),
 ∀A:K→Spin R,run p (pack A (keys (a::xs)++tail))=(evalWord A (a::xs),pack A tail):=by
 induction xs generalizing a with
 | nil=>
   refine ⟨turn a.2 _,?_⟩;intro A
   change run (turn a.2 _) (A a.1,pack A tail)=(signed a.2 (A a.1)*1,pack A tail)
   rw [turns,unitR]
 | cons b bs ih=>
   obtain ⟨q,h⟩:=ih b
   let p:Gate (keys (a::b::bs)++tail).length (tail.length+1):=
     .chain (turn a.2 _) (.chain (.under q) (.merge _))
   refine ⟨p,?_⟩;intro A
   change run (.merge _) (run (.under q) (run (turn a.2 _) (A a.1,pack A (keys (b::bs)++tail))))=_
   rw [turns];simp only [run,h];rfl
theorem bundle (ws:List (SignedWord K))(occupied:∀w∈ws,w≠[]):
 ∃p:Gate (allKeys ws).length ws.length,∀A:K→Spin R,run p (pack A (allKeys ws))=pack (evalWord A) ws:=by
 induction ws with
 | nil=>exact ⟨.id _,fun _=>rfl⟩
 | cons w ws ih=>
   have rest:∀w∈ws,w≠[]:=fun w h=>occupied w (List.mem_cons.mpr (.inr h))
   obtain ⟨p,all⟩:=ih rest;cases w with
   | nil=>exact False.elim (occupied [] List.mem_cons_self rfl)
   | cons a bs=>
     obtain ⟨q,h⟩:=gather (R:=R) a bs (allKeys ws)
     refine ⟨.chain q (.under p),?_⟩;intro A
     change run (.under p) (run q (pack A (keys (a::bs)++allKeys ws)))=_
     rw [h];simp only [run,all,pack];rfl
theorem compile (pool:List K)(ws:List (SignedWord K))(legal:legalWords ws)(available:∀k∈allKeys ws,k∈pool):
 ∃p:Gate pool.length ws.length,∀A:K→Spin R,run p (pack A pool)=pack (evalWord A) ws:=by
 obtain ⟨s,lookup⟩:=select_circuit (R:=R) pool (allKeys ws) legal.2 available
 obtain ⟨p,e⟩:=bundle (R:=R) ws legal.1
 exact ⟨.chain s p,fun A=>by simp only [run,lookup,e]⟩
#print axioms compile
end LQG.Kinematics.AnalyticMesh.HaarCircuit
