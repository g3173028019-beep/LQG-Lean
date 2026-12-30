import Std
namespace LQG.Geometry.GlobalMatterControl
open Lean.Grind
variable {R:Type} [CommRing R]
def ann (x:R):List R→R
 | []=>1
 | d::l=>(d*d-x*x)*ann x l
def den : List R→R
 | []=>1
 | d::l=>d*d*den l
def reciprocal (x:R):List R→R
 | []=>0
 | d::l=>d*d*reciprocal x l+x*ann x l
theorem bezout (x:R)(l:List R):x*reciprocal x l+ann x l=den l:=by
 induction l with
 | nil=>dsimp [ann,reciprocal,den];grind
 | cons d l ih=>
   dsimp only [ann,reciprocal,den]
   have h:=congrArg (fun t:R=>d*d*t) ih
   grind
theorem root (d x:R)(l:List R)(h:d∈l)(sq:x*x=d*d):ann x l=0:=by
 induction l with
 | nil=>simp at h
 | cons b l ih=>
   rcases List.mem_cons.mp h with eq|old
   · subst b;dsimp only [ann];grind
   · dsimp only [ann];rw [ih old];grind
theorem isolate (d x u:R)(l:List R)(h:d∈l)(sq:x*x=d*d):reciprocal x l*(x*u)=den l*u:=by
 have h1:=bezout x l
 rw [root d x l h sq] at h1
 have hu:=congrArg (fun t:R=>t*u) h1
 grind
theorem cancel (c d u y i j k:R)(hj:j=y+d*u)(hs:i+j+k= -c*u): c*j+d*(i+j+k)=c*y:=by grind
#print axioms isolate
#print axioms cancel
end LQG.Geometry.GlobalMatterControl
