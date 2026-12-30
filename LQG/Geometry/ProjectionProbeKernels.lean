import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.ProjectionProbeKernels
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
theorem angular_ward (c s t:R) (h:c^2+s^2=1):cadd (cmul (c,t*s) (c,t*s)) (cmul (-s,t*c) (-s,t*c))=(1-t^2,0):=by
 have H:=congrArg (fun z:R=>t^2*z) h
 apply Prod.ext <;> simp only [cadd,cmul] <;> grind
structure Form (R:Type) where
 a:R
 b:R
 c:R
 d:R
 e:R
 f:R
def Q (A:Form R) (x:V R):R:=A.a*x.x^2+A.b*x.y^2+A.c*x.z^2+2*(A.d*x.x*x.y+A.e*x.x*x.z+A.f*x.y*x.z)
theorem replica (A B:Form R) (u r s p:V R):let x:=plus u r;let y:=plus u s;let z:=plus r s; Q A y+Q A (minus x z)+Q B x+Q B (minus y z)=2*(Q A u+Q B u+Q A s+Q B r) ∧ dot p (cross z (minus x y))= -2*dot p (cross r s):=by
 simp only [Q,plus,minus,cross,dot];grind
theorem physical_toggle (v w:V R):cross (cross v w) v=minus (times (norm v) w) (times (dot v w) v):=by
 cases v;cases w;simp only [cross,norm,dot,times,minus,V.mk.injEq];grind
def hits (u:Nat→Bool):Nat→Nat
 | 0=>0
 | n+1=>hits u n+(if u n then 1 else 0)
theorem apart_count (u v:Nat→Bool):∀n,(∀i,i<n→u i=false ∨ v i=false)→hits u n+hits v n≤n:=by
 intro n;induction n with
 | zero=>intro h;simp [hits]
 | succ n ih=>
   intro h;have z:=ih (fun i hi=>h i (by omega));have e:=h n (by omega)
   simp only [hits];cases U:u n <;> cases V:v n <;> simp [U,V] at e ⊢ <;> omega
theorem overlap (d:Nat) (u v:Nat→Bool) (p:d≤hits u (2*d-1)) (q:d≤hits v (2*d-1)) (pos:0<d):∃i,i<2*d-1 ∧ u i=true ∧ v i=true:=by
 apply Classical.byContradiction;intro no
 have H:∀i,i<2*d-1→u i=false ∨ v i=false:=by
   intro i hi;by_cases a:u i=true
   · by_cases b:v i=true
     · exact False.elim (no ⟨i,hi,a,b⟩)
     · right;cases k:v i <;> simp_all
   · left;cases k:u i <;> simp_all
 have z:=apart_count u v _ H;omega
#print axioms angular_ward
#print axioms replica
#print axioms physical_toggle
#print axioms overlap
end LQG.Geometry.ProjectionProbeKernels
