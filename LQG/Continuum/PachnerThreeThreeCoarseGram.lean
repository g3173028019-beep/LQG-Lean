import LQG.Continuum.PachnerThreeThreeHolonomy
/-! The *other* triangulation of the same changed boundary. Project
its three exterior vertices onto the spacelike normal plane to 345.
Every entry is obtained by the Lorentzian Schur complement at vertex 3,
not specified independently. Scaling its Gram matrix by 30235 clears
denominators and leaves angles invariant. -/
namespace LQG.Continuum.ReggeCube.ThreeThree.Coarse
open LQG.Continuum.ReggeCube.ThreeThree
def dist (i j:Nat):Rat:=(s i j:Rat)+if (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) then 72/101 else 0
theorem from_the_same_charts (r:Fin 3)(i j:Fin 6)
 (I:active r.val i.val=true)(J:active r.val j.val=true):
 lenQ (chart r.val i.val) (chart r.val j.val)=dist i.val j.val:=length_data _ _ _ I J
def g (i j:Nat):Rat:=(dist 3 i+dist 3 j-dist i j)/2
def hd:Rat:=g 4 4*g 5 5-g 4 5^2
def Q (i j:Nat):Rat:=30235*(g i j-
 (g i 4*g 5 5*g 4 j-g i 4*g 4 5*g 5 j-g i 5*g 5 4*g 4 j+g i 5*g 4 4*g 5 j)/hd)
theorem hinge_timelike:hd= -1088460/10201 ∧ hd<0:=by decide +kernel
theorem normal_gram:
 ((List.range 3).map fun i=>(List.range 3).map fun j=>Q i j)=
 [[89769,-35155,-66386],[-35155,129965,-100870],[-66386,-100870,162624]]:=by decide +kernel
theorem local_openings:
 Q 0 0*Q 1 1-Q 0 1^2=10430954060 ∧
 Q 1 1*Q 2 2-Q 1 2^2=10960671260 ∧
 Q 2 2*Q 0 0-Q 2 0^2=10191492860 ∧ Q 0 0*Q 1 1*Q 2 2=1897306250495040:=by decide +kernel
/-- No simultaneous development in a common two-dimensional normal
plane, although every two-by-two normal wedge is strictly positive. -/
theorem no_global_flat_gram:
 Q 0 0*(Q 1 1*Q 2 2-Q 1 2^2)-Q 0 1*(Q 0 1*Q 2 2-Q 1 2*Q 2 0)+
 Q 2 0*(Q 0 1*Q 1 2-Q 1 1*Q 2 0)= -260643937752000:=by decide +kernel
#print axioms normal_gram
#print axioms no_global_flat_gram
end LQG.Continuum.ReggeCube.ThreeThree.Coarse
