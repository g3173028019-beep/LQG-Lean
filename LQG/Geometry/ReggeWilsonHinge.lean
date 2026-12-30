import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.ReggeWilsonHinge
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
abbrev PairV (R:Type):=V R×V R
def ray (u v x:V R):V R:=times (dot v x) u
def moved : List (PairV R)→V R→V R | [],x=>x | (u,v)::l,x=>moved l (ray u v x)
def amp (p:V R):List (PairV R)→R | []=>1 | (u,v)::l=>dot v p*amp u l
def lastV (p:V R):List (PairV R)→V R | []=>p | (u,_)::l=>lastV u l
theorem dscale (b p:V R)(t:R):dot b (times t p)=t*dot b p:=by simp only [dot,times];grind
theorem path (l:List (PairV R)) (p:V R) (t:R):moved l (times t p)=times (t*amp p l) (lastV p l):=by
 induction l generalizing p t with
 | nil=>simp only [moved,amp,lastV];congr 1;grind
 | cons e l ih=>rcases e with ⟨u,v⟩;simp only [moved,ray,dscale,ih,amp,lastV];congr 1;grind
def tr (f:V R→V R):R:=(f ⟨1,0,0⟩).x+(f ⟨0,1,0⟩).y+(f ⟨0,0,1⟩).z
theorem loop_trace (l:List (PairV R)) (u v:V R):tr (fun x=>moved l (ray u v x))=amp u l*dot v (lastV u l):=by simp only [tr,ray,path];simp only [times,dot];grind
def cheb5 (x:Rat):Rat:=16*x^5-20*x^3+5*x
theorem regular5:1+2*cheb5 (1/3)=725/243 ∧ ((1/3:Rat)^5)=1/243 ∧ (1+(1/3:Rat)^5)/4=61/243:=by decide +kernel
#print axioms path
#print axioms loop_trace
#print axioms regular5
end LQG.Geometry.ReggeWilsonHinge
