import LQG.Geometry.WeightedTripleIncidence
namespace LQG.Geometry.UnclampedPositiveFrame
open Lean.Grind LQG.Geometry.OrientedTripleIncidence LQG.Geometry.WeightedTripleIncidence
variable {I J R:Type} [CommRing R]
theorem rectangular (is:List I) (js:List J) (f:I→J→R):S is (fun i=>S js (f i))=S js (fun j=>S is (fun i=>f i j)):=by
 induction is with
 | nil=>change 0=S js (fun _=>0);symm;apply zeros;intro _ _;rfl
 | cons i is ih=>simp only [S,ih,plus]
theorem adjoint (is:List I) (js:List J) (a:I→J→R) (u:I→R) (v:J→R):S is (fun i=>u i*S js (fun j=>a i j*v j))=S js (fun j=>v j*S is (fun i=>a i j*u i)):=by
 calc
  _=S is (fun i=>S js (fun j=>u i*(a i j*v j))):=same is _ _ (fun i _=>(scale js (u i) _).symm)
  _=S js (fun j=>S is (fun i=>u i*(a i j*v j))):=rectangular is js _
  _=_:=by apply same;intro j _;rw [←scale];apply same;intro i _;grind
theorem defect (is:List I) (u v:I→R):S is (fun i=>(u i-v i)^2)=S is (fun i=>(u i)^2)-2*S is (fun i=>u i*v i)+S is (fun i=>(v i)^2):=by
 induction is with
 | nil=>simp only [S];grind
 | cons i is ih=>simp only [S,ih];grind
#print axioms adjoint
#print axioms defect
end LQG.Geometry.UnclampedPositiveFrame
