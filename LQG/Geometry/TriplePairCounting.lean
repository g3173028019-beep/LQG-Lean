import LQG.Geometry.OrderedCircuitEnergy
/-! Contractions of a one- and a two-body observable into the sum
over all unordered triples. No approximated binomial coefficients. -/
namespace LQG.Geometry.TriplePairCounting
open Lean.Grind Std
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.WeightedTripleIncidence LQG.Geometry.OrderedCircuitEnergy
variable {A R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
theorem constant (l:List A) (v:R):S l (fun _=>v)=(l.length:R)*v:=by
 induction l with
 | nil=>simp only [S,List.length_nil,Semiring.natCast_zero];grind
 | cons a l ih=>simp only [S,List.length_cons,Semiring.natCast_succ,ih];grind
theorem pairRows (l:List A) (p:A→R):
 pairs l (fun a b=>p a+p b)=((l.length:R)-1)*S l p:=by
 induction l with
 | nil=>simp only [pairs,S];grind
 | cons a l ih=>
   have E:=plus l (fun _=>p a) p
   rw [constant] at E
   simp only [pairs,E,ih,S,List.length_cons,Semiring.natCast_succ];grind
theorem triplePairs (l:List A) (g:A→A→R):
 triples l (fun a b c=>g a b+g a c+g b c)=((l.length:R)-2)*pairs l g:=by
 induction l with
 | nil=>simp only [pairs,triples];grind
 | cons a l ih=>
   have E:=pair_plus l (fun b c=>g a b+g a c) g
   rw [pairRows] at E
   simp only [triples,E,ih,pairs,List.length_cons,Semiring.natCast_succ];grind
theorem pairCount (l:List A) (v:R):2*pairs l (fun _ _=>v)=(l.length:R)*((l.length:R)-1)*v:=by
 have h:=pairRows l (fun _=>v)
 rw [constant] at h
 have E:=pair_same l (fun _ _=>v+v) (fun _ _=>2*v) (by intros; grind)
 rw [E,pair_scale] at h;grind
theorem tripleCount (l:List A) (v:R):6*triples l (fun _ _ _=>v)=(l.length:R)*((l.length:R)-1)*((l.length:R)-2)*v:=by
 have h:=triplePairs l (fun _ _=>v)
 have e:=triple_same l (fun _ _ _=>v+v+v) (fun _ _ _=>3*v) (by intros;grind)
 rw [e,triple_scale] at h
 have p:=pairCount l v;grind
theorem symmetricRows (l:List A) (q:A→A→R) (sym:∀a b,q a b=q b a):
 S l (fun a=>S l (q a))=S l (fun a=>q a a)+2*pairs l q:=by
 induction l with
 | nil=>simp only [pairs,S];grind
 | cons a l ih=>
   have E:=same l (fun b=>q b a) (q a) (fun b _=>sym b a)
   simp only [S,plus,ih,E,pairs];grind
#print axioms triplePairs
#print axioms tripleCount
end LQG.Geometry.TriplePairCounting
