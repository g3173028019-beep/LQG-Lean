import LQG.Geometry.WeightedTripleIncidence
/-! Exact fourth-order incidence contraction giving the Hilbert–Schmidt
four-circuit energy. Signs are fixed for the actual ordered labels,
not inferred from numerical spectra. -/
namespace LQG.Geometry.OrderedCircuitEnergy
open Lean.Grind Std LQG.Geometry.OrientedTripleIncidence LQG.Geometry.WeightedTripleIncidence
variable {X R:Type} [CommRing R]
def four : List X→(X→X→X→X→R)→R | [],_=>0 | a::l,F=>triples l (F a)+four l F
def circ (w:X→X→X→R) (a b c d:X):=w a b c-w a b d+w a c d-w b c d
theorem triple_sum (l:List X) (p q:X→X→X→R):
 triples l (fun a b c=>p a b c+q a b c)=triples l p+triples l q:=by
 induction l with
 | nil=>simp only [triples];grind
 | cons a l ih=>simp only [triples,pair_plus,ih];grind
theorem triple_same (l:List X) (p q:X→X→X→R) (eq:∀x,x∈l→∀y,y∈l→∀z,z∈l→p x y z=q x y z):
 triples l p=triples l q:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [triples,triples,pair_same l (p a) (q a) (fun x y hx hy=>eq a (.head _) x (.tail _ hx) y (.tail _ hy)),ih (fun x hx y hy z hz=>eq x (.tail _ hx) y (.tail _ hy) z (.tail _ hz))]
theorem pair_scale (l:List X) (r:R) (p:X→X→R):pairs l (fun x y=>r*p x y)=r*pairs l p:=by
 induction l with
 | nil=>simp [pairs];grind
 | cons a l ih=>simp only [pairs,scale,ih];grind
theorem triple_scale (l:List X) (r:R) (p:X→X→X→R):triples l (fun x y z=>r*p x y z)=r*triples l p:=by
 induction l with
 | nil=>simp [triples];grind
 | cons a l ih=>simp only [triples,pair_scale,ih];grind
structure Alternating (K:X→X→X→X→R):Prop where
 repeat1:∀a b c,K a b c a=0
 repeat2:∀a b c,K a b c b=0
 repeat3:∀a b c,K a b c c=0
 swap34:∀a b c d,K a b c d= -K a b d c
 cycle234:∀a b c d,K a b c d=K a d b c
 cycle4:∀a b c d,K a b c d= -K d a b c

theorem shuffle (l:List X) (K:X→X→X→X→R) (a:Alternating K) (w:X→X→X→R):
 triples l (fun x y z=>w x y z*S l (K x y z))=four l (fun x y z t=>circ w x y z t*K x y z t):=by
 induction l with
 | nil=>rfl
 | cons x l ih=>
   have D:=ward l (K x) (a.repeat2 x) (a.repeat3 x) (a.swap34 x) (a.cycle234 x) (w x)
   have E:triples l (fun u v z=>w u v z*(K u v z x+S l (K u v z)))=
      triples l (fun u v z=> -w u v z*K x u v z)+triples l (fun u v z=>w u v z*S l (K u v z)):=by
     rw [←triple_sum];apply triple_same;intro u _ v _ z _
     rw [a.cycle4 u v z x];grind
   have B:triples l (fun u v z=>dp (w x) u v z*K x u v z)+triples l (fun u v z=> -w u v z*K x u v z)=
      triples l (fun u v z=>circ w x u v z*K x u v z):=by
     rw [←triple_sum];apply triple_same;intro u _ v _ z _;unfold dp circ;grind
   change pairs l (fun u v=>w x u v*(K x u v x+S l (K x u v)))+
       triples l (fun u v z=>w u v z*(K u v z x+S l (K u v z)))=
       triples l (fun u v z=>circ w x u v z*K x u v z)+four l (fun u v z t=>circ w u v z t*K u v z t)
   simp only [a.repeat1,AddCommMonoid.zero_add];rw [D,E,ih,←B];grind
structure AlternatingThree (w:X→X→X→R):Prop where
 d1:∀a b,w a b a=0
 d2:∀a b,w a a b=0
 d3:∀a b,w a b b=0
 sw1:∀a b c,w a b c= -w b a c
 sw2:∀a b c,w a b c= -w a c b

theorem circ_alt (w:X→X→X→R) (h:AlternatingThree w):Alternating (circ w):=by
 have cc (a b c:X):w a b c=w c a b:=by have x:=h.sw2 a b c;have y:=h.sw1 a c b;grind
 constructor
 · intro a b c;simp only [circ,h.d1,cc b c a];grind
 · intro a b c;simp only [circ,h.d3,h.d1];have e:=h.sw2 a b c;grind
 · intro a b c;simp only [circ,h.d3];grind
 · intro a b c d;unfold circ;have h1:=h.sw2 a c d;have h2:=h.sw2 b c d;grind
 · intro a b c d;unfold circ;have h1:=h.sw2 a b d;have h2:=h.sw2 a c d;have k:=cc b c d;grind
 · intro a b c d;unfold circ;have h1:=cc a b d;have h2:=cc a c d;have h3:=cc b c d;grind
/-- The traced row and column factors have no extra 3! or 4! factor:
indices are summed over sorted simplices exactly once. -/
theorem energy (l:List X) (w z:X→X→X→R) (h:AlternatingThree w):
 triples l (fun a b c=>z a b c*S l (circ w a b c))=
 four l (fun a b c d=>circ z a b c d*circ w a b c d):=shuffle l _ (circ_alt w h) z
#print axioms energy
end LQG.Geometry.OrderedCircuitEnergy
