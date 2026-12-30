import Std
/-! Exact ordered ladder fluctuation of arbitrarily inhomogeneous magnetic coherent packet. -/
namespace LQG.Geometry.CollinearCoherentWard
open Lean.Grind
variable {R:Type} [CommRing R]
structure Site (R:Type) [CommRing R] where
 a:R
 b:R
 u:R
 v:R
 norm:a*u+b*v=1
structure Jet (R:Type) where
 c:R
 s:R
 t:R
 st:R
def times (x y:Jet R):Jet R:=⟨x.c*y.c,x.s*y.c+x.c*y.s,x.t*y.c+x.c*y.t,x.st*y.c+x.s*y.t+x.t*y.s+x.c*y.st⟩
def slot (z:Site R):Jet R:=⟨z.a*z.u+z.b*z.v,z.b*z.u,z.a*z.v,z.b*z.v⟩
def full : List (Site R)→Jet R
 | []=>⟨1,0,0,0⟩
 | z::zs=>times (slot z) (full zs)
def defects : List (Site R)→R
 | []=>0
 | z::zs=>(z.b*z.v)^2+defects zs
theorem measured (l:List (Site R)) : (full l).c=1 ∧ (full l).st=(full l).s*(full l).t+defects l := by
 induction l with
 | nil=>simp only [full,defects];grind
 | cons z l ih=>
   have N:=z.norm
   have W:(z.b*z.v)-(z.b*z.u)*(z.a*z.v)=(z.b*z.v)^2:=by grind
   simp only [full,times,slot,defects,N,ih.1,ih.2];grind
theorem isolated (l:List (Site R)) (centered:(full l).s=0) : (full l).st=defects l:=by rw [(measured l).2,centered];grind
#print axioms measured
#print axioms isolated
end LQG.Geometry.CollinearCoherentWard
