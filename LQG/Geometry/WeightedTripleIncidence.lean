import LQG.Geometry.OrientedTripleIncidence
/-! The physical signed triples are tested against a discrete two-form.
Its exact part p_ab−p_ac+p_bc couples only to Gauss row sums. -/
namespace LQG.Geometry.WeightedTripleIncidence
open Lean.Grind Std LQG.Geometry.OrientedTripleIncidence
variable {X R:Type} [CommRing R]
def dp (p:X→X→R) (a b c:X):=p a b-p a c+p b c
theorem scale (l:List X) (x:R) (f:X→R):S l (fun i=>x*f i)=x*S l f:=by
 induction l with
 | nil=>simp only [S];grind
 | cons a l ih=>simp only [S,ih];grind
theorem exchange (l:List X) (p:X→R) (h:X→X→R) (diag:∀a,h a a=0) (neg:∀a b,h a b= -h b a):
 S l (fun b=>p b*S l (h b))=pairs l (fun a b=>(p a-p b)*h a b):=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have e:S l (fun b=>p b*(h b a+S l (h b)))=
      S l (fun b=> -(p b*h a b))+S l (fun b=>p b*S l (h b)):=by
     rw [←plus];apply same;intro b _;rw [neg b a];grind
   have side:p a*S l (h a)+S l (fun b=> -(p b*h a b))=
     S l (fun b=>(p a-p b)*h a b):=by
     rw [←scale,←plus];apply same;intro b _;grind
   change p a*(h a a+S l (h a))+S l (fun b=>p b*(h b a+S l (h b)))=
     S l (fun b=>(p a-p b)*h a b)+pairs l (fun a b=>(p a-p b)*h a b)
   rw [e,diag,ih,←side];grind

theorem ward (l:List X) (q:X→X→X→R) (rep1:∀a b,q a b a=0)
 (rep2:∀a b,q a b b=0) (swap:∀a b c,q a b c= -q a c b) (cycle:∀a b c,q a b c=q c a b) (p:X→X→R):
 pairs l (fun a b=>p a b*S l (q a b))=triples l (fun a b c=>dp p a b c*q a b c):=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have A:=exchange l (p a) (q a) (rep2 a) (swap a)
   have P:pairs l (fun x y=>p x y*(q x y a+S l (q x y)))=
     pairs l (fun x y=>p x y*q a x y)+pairs l (fun x y=>p x y*S l (q x y)):=by
     rw [←pair_plus];apply pair_same;intro x y _ _;rw [cycle x y a];grind
   have B:pairs l (fun x y=>(p a x-p a y)*q a x y)+pairs l (fun x y=>p x y*q a x y)=
      pairs l (fun x y=>dp p a x y*q a x y):=by
     rw [←pair_plus];apply pair_same;intro x y _ _;unfold dp;grind
   change S l (fun x=>p a x*(q a x a+S l (q a x)))+pairs l (fun x y=>p x y*(q x y a+S l (q x y)))=
     pairs l (fun x y=>dp p a x y*q a x y)+triples l (fun a b c=>dp p a b c*q a b c)
   simp only [rep1,AddCommMonoid.zero_add];rw [A,P,ih,←B];grind
#print axioms ward
end LQG.Geometry.WeightedTripleIncidence
