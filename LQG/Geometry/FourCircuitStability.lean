import LQG.Geometry.TriplePairCounting
/-! A quantitative stability estimate for the complete equal-spin AL
trace response under perturbing the actual triple-orientation array.
Every ordered triple has N−3 incidences with tetrahedral subsets. -/
namespace LQG.Geometry.FourCircuitStability
open Lean.Grind Std
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.OrderedCircuitEnergy LQG.Geometry.TriplePairCounting
variable {X R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def faces (g:X→X→X→R) (a b c d:X):=g a b c+g a b d+g a c d+g b c d
theorem occurrences (l:List X) (g:X→X→X→R):
 four l (faces g)=((l.length:R)-3)*triples l g:=by
 induction l with
 | nil=>simp only [four,triples];grind
 | cons a l ih=>
   have h:=triple_sum l (fun b c d=>g a b c+g a b d+g a c d) g
   rw [triplePairs l (g a)] at h
   change triples l (faces g a)=_ at h
   simp only [four,h,ih,triples,List.length_cons,Semiring.natCast_succ];grind
theorem fourScale (l:List X) (r:R) (F:X→X→X→X→R):four l (fun a b c d=>r*F a b c d)=r*four l F:=by
 induction l with
 | nil=>simp [four];grind
 | cons a l ih=>simp only [four,triple_scale,ih];grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem leS (l:List X) (f g:X→R) (h:∀x,f x≤g x):S l f≤S l g:=by
 induction l with
 | nil=>change (0:R)≤0;grind
 | cons a l ih=>have H:=h a;simp only [S];grind
theorem leP (l:List X) (f g:X→X→R) (h:∀a b,f a b≤g a b):pairs l f≤pairs l g:=by
 induction l with
 | nil=>change (0:R)≤0;grind
 | cons a l ih=>have H:=leS l (f a) (g a) (h a);simp only [pairs];grind
theorem leT (l:List X) (f g:X→X→X→R) (h:∀a b c,f a b c≤g a b c):triples l f≤triples l g:=by
 induction l with
 | nil=>change (0:R)≤0;grind
 | cons a l ih=>have H:=leP l (f a) (g a) (h a);simp only [triples];grind
theorem leF (l:List X) (f g:X→X→X→X→R) (h:∀a b c d,f a b c d≤g a b c d):four l f≤four l g:=by
 induction l with
 | nil=>change (0:R)≤0;grind
 | cons a l ih=>have H:=leT l (f a) (g a) (h a);simp only [four];grind
theorem localBound (a b c d:R):(a-b+c-d)^2≤4*(a^2+b^2+c^2+d^2):=by
 have s1:=OrderedRing.sq_nonneg (a:=a+b);have s2:=OrderedRing.sq_nonneg (a:=a-c)
 have s3:=OrderedRing.sq_nonneg (a:=a+d);have s4:=OrderedRing.sq_nonneg (a:=b+c)
 have s5:=OrderedRing.sq_nonneg (a:=b-d);have s6:=OrderedRing.sq_nonneg (a:=c+d)
 grind
theorem stable (l:List X) (u:X→X→X→R):four l (fun a b c d=>(circ u a b c d)^2)≤
  4*((l.length:R)-3)*triples l (fun a b c=>(u a b c)^2):=by
 let g:=fun a b c=>(u a b c)^2
 have E:=leF l (fun a b c d=>(circ u a b c d)^2) (fun a b c d=>4*faces g a b c d)
   (fun a b c d=>localBound (u a b c) (u a b d) (u a c d) (u b c d))
 rw [fourScale,occurrences] at E;grind
#print axioms stable
end LQG.Geometry.FourCircuitStability
