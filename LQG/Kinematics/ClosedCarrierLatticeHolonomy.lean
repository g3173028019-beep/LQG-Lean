import LQG.Kinematics.ClosedCarrierDeckGroup
import LQG.Kinematics.ClosedCarrierWindings
/-! On a real finite cyclic graph, oriented steps query their own link
variables, reversing by the inverse of the *preceding* link. Products
are in path order. Every closed link word, including arbitrary local
retracings, gives the corresponding integer power of the once-around
monodromy. No Abelian commutation of edge labels is used. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
universe u
variable {G : Type u} [One G] [Mul G] [Inv G] [Laws G]
open Laws
def step (B : Int → G) (s : Int) : Bool → G
  | true=>B s | false=>(B (s-1))⁻¹
def eval (B : Int → G) (s : Int) : Word → G
  | []=>1 | b::w=>step B s b * eval B (s+sign b) w
theorem eval_append (B : Int → G) (s : Int) (u v : Word) :
    eval B s (u++v)=eval B s u*eval B (s+disp u) v := by
  induction u generalizing s with
  | nil=>simp only [List.nil_append,eval,disp,Int.add_zero,unitL]
  | cons b u ih=>simp only [List.cons_append,eval,disp,ih,assoc,Int.add_assoc]
theorem eval_deform (B : Int → G) {u v : Word} (h : Deform u v) (s : Int) :
    eval B s u=eval B s v := by
  induction h generalizing s with
  | refl=>rfl
  | cons b _ ih=>simp only [eval,ih]
  | symm _ ih=>exact (ih s).symm
  | trans _ _ ih jk=>exact (ih s).trans (jk s)
  | back b w=>
    cases b with
    | true=>
      change B s *((B ((s+1)-1))⁻¹ *eval B ((s+1)+(-1)) w)=_
      rw [show s+1-1=s by omega,show (s+1)+(-1)=s by omega,inv_right]
    | false=>
      change (B (s-1))⁻¹ *(B (s+(-1))*eval B ((s+(-1))+1) w)=_
      rw [show s+(-1)=s-1 by omega,show (s-1)+1=s by omega,inv_left]

/-- Anchor-free physical vertices: integer lifts differing by N
periods refer to precisely the same one of the N graph vertices. -/
def vertex (N : Nat) (pos : 0<N) (s : Int) : Fin N :=
  ⟨(s%(N:Int)).toNat,by have h:=Int.emod_lt_of_pos s (show (0:Int)<N by omega);omega⟩
theorem vertex_deck (N : Nat) (pos : 0<N) (s n : Int) :
    vertex N pos (s+n*N)=vertex N pos s := by
  apply Fin.ext;simp only [vertex,Int.add_mul_emod_self_right]
variable (N : Nat) (pos : 0<N) (A : Fin N → G)
abbrev bank (s : Int) := A (vertex N pos s)
theorem eval_deck (s n : Int) (w : Word) :
    eval (bank N pos A) (s+n*N) w=eval (bank N pos A) s w := by
  induction w generalizing s with
  | nil=>rfl
  | cons b w ih=>
    simp only [eval]
    rw [show s+n*N+sign b=(s+sign b)+n*N by omega,ih]
    congr 1
    cases b with
    | true=>exact congrArg A (vertex_deck ..)
    | false=>
      change (A (vertex N pos ((s+n*N)-1)))⁻¹=(A (vertex N pos (s-1)))⁻¹
      rw [show s+n*N-1=(s-1)+n*N by omega,vertex_deck]
def circuit (s k : Int) : G := eval (bank N pos A) s (normal (k*N))
theorem circuit_add (s m n : Int) :
    circuit N pos A s (m+n)=circuit N pos A s m*circuit N pos A s n := by
  let u:=normal (m*N);let v:=normal (n*N)
  have d : disp (normal ((m+n)*N))=disp (u++v) := by simp [u,v,disp_append,disp_normal,Int.add_mul]
  have e:=(complete _ _).mpr d
  have eq:=eval_deform (bank N pos A) e s
  rw [eval_append,show disp u=m*N from disp_normal _,eval_deck] at eq
  exact eq
theorem actual_winding (s : Int) (w : Word) (hw : Closed N w) :
    eval (bank N pos A) s w = deckPower (circuit N pos A s 1) (winding N w) := by
  have d : disp w = disp (normal (winding N w*N)) := by rw [disp_normal,display hw,Int.mul_comm]
  have e:=eval_deform (bank N pos A) ((complete _ _).mpr d) s
  refine e.trans ?_
  apply steps_determine (circuit N pos A s 1) (f:=circuit N pos A s) (h:=deckPower _) _ _ (power_step _)
  · change eval _ s (normal (0*(N:Int)))=1;rw [Int.zero_mul];rfl
  · intro k;exact circuit_add N pos A s k 1
#print axioms eval_deform
#print axioms actual_winding
end LQG.Kinematics.ClosedCarrier.CyclicWord
