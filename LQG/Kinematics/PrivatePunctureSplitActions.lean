import LQG.Kinematics.ClosedCarrierDeckGroup
/-! Exact action at a private surface cut on a holonomy edge, uniformly in
any number of independently addressable edges. A two-sided prescription
(x a,b y) has total insertion k=a b. Local Gauss at that physical cut
converts this to (x k,y) even for noncommuting matrices. Conversely,
vertex Gauss plus all net flux insertions generate independent left and
right translations of BOTH halves, not only of their coarse product. -/
namespace LQG.Kinematics.ClosedCarrier.PrivateSplit
universe u v w
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G] {I:Type v}
structure Split (I:Type v) (G:Type u) where
  incoming:I→G
  outgoing:I→G
theorem Split.ext {A B:Split I G} (p:∀i,A.incoming i=B.incoming i) (q:∀i,A.outgoing i=B.outgoing i):A=B:=by
  have eq {A B:Split I G} (p:A.incoming=B.incoming) (q:A.outgoing=B.outgoing):A=B:=by cases A;cases B;congr
  exact eq (funext p) (funext q)
def coarse (A:Split I G) (i:I):G:=A.incoming i*A.outgoing i
def twoSide (a b:I→G) (A:Split I G):Split I G:=
  ⟨fun i=>A.incoming i*a i,fun i=>b i*A.outgoing i⟩
def gauge (g:I→G) (A:Split I G):Split I G:=twoSide (fun i=>(g i)⁻¹) g A
def incoming (k:I→G) (A:Split I G):Split I G:=⟨fun i=>A.incoming i*k i,A.outgoing⟩
def outgoing (k:I→G) (A:Split I G):Split I G:=⟨A.incoming,fun i=>k i*A.outgoing i⟩
theorem actual_insertion (a b:I→G) (A:Split I G) (i:I):
    coarse (twoSide a b A) i=A.incoming i*(a i*b i)*A.outgoing i:=by
  dsimp [coarse,twoSide];rw [assoc,assoc,assoc]
theorem no_gauge_change (g:I→G) (A:Split I G):coarse (gauge g A)=coarse A:=by
  funext i;rw [gauge,actual_insertion,inverseL,unitR];rfl
theorem transfer_rule (a b:I→G) (A:Split I G):
    gauge (fun i=>(b i)⁻¹) (twoSide a b A)=incoming (fun i=>a i*b i) A:=by
  apply Split.ext <;> intro i <;> dsimp [gauge,twoSide,incoming] <;> simp only [inv_inv,assoc,inv_left]
theorem other_half (k:I→G) (A:Split I G):incoming k (gauge k A)=outgoing k A:=by
  apply Split.ext <;> intro i <;> dsimp [incoming,gauge,twoSide,outgoing] <;> simp only [assoc,inverseL,unitR]
theorem local_covariance (k g:I→G) (A:Split I G):
    gauge g (incoming k A)=incoming (fun i=>g i*k i*(g i)⁻¹) (gauge g A):=by
  apply Split.ext <;> intro i <;> dsimp [gauge,twoSide,incoming] <;> simp only [assoc,inv_left]

/-- Local generators need only realize the prescribed net element; the
division of the kick between the two sides is NOT fixed or central. -/
def Realizes (a b:(I→G)→I→G):Prop:=∀k i,a k i*b k i=k i
def Operations (a b:(I→G)→I→G) (A B:Split I G):Prop:=
  ∃u v p q r:I→G,B=gauge u (twoSide (a v) (b v) (gauge p (twoSide (a q) (b q) (gauge r A))))
theorem transitive (a b:(I→G)→I→G) (net:Realizes a b) (A B:Split I G):Operations a b A B:=by
  let L:=fun i=>B.outgoing i*(A.outgoing i)⁻¹
  let R:=fun i=>(A.incoming i)⁻¹*B.incoming i
  have K (k:I→G) (S:Split I G):gauge (fun i=>(b k i)⁻¹) (twoSide (a k) (b k) S)=incoming k S:=by
    rw [transfer_rule,show (fun i=>a k i*b k i)=k from funext (net k)]
  refine ⟨fun i=>(b R i)⁻¹,R,fun i=>(b L i)⁻¹,L,L,?_⟩
  rw [K,K,other_half]
  apply Split.ext <;> intro i <;> dsimp [L,R,incoming,outgoing] <;>
    simp only [assoc,inv_right,inverseL,unitR]

/-- A deterministic gauge-invariant cylinder that is fixed by ordinary
independent net surface kicks can depend on no refined half-link. -/
theorem fixed_only_constants {X:Type w} (a b:(I→G)→I→G) (net:Realizes a b) (obs:Split I G→X)
    (gi:∀g A,obs (gauge g A)=obs A) (fi:∀k A,obs (twoSide (a k) (b k) A)=obs A) (A B:Split I G):
    obs B=obs A:=by obtain ⟨u,v,p,q,r,e⟩:=transitive a b net A B;rw [e,gi,fi,gi,fi,gi]
#print axioms transfer_rule
#print axioms transitive
#print axioms fixed_only_constants
end LQG.Kinematics.ClosedCarrier.PrivateSplit
