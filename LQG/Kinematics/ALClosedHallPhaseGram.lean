import LQG.Kinematics.WilsonPetalOrientation
/-! For any number of complex tangent Hall labels, the actual graph
Gauss moment determines precisely the difference (complex Gram)*Gram
minus (physical Hermitian Gram)^2. The right hand side is computed
from the REAL transported electric--magnetic cross product. -/
namespace LQG.Kinematics.HallClosedGram
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
structure C (R:Type) where
 re:R
 im:R
structure Z (R:Type) where
 x:V R
 y:V R
def plus (p q:C R):C R:=⟨p.re+q.re,p.im+q.im⟩
def minus (p q:C R):C R:=⟨p.re-q.re,p.im-q.im⟩
def times (p q:C R):C R:=⟨p.re*q.re-p.im*q.im,p.re*q.im+p.im*q.re⟩
def bar (p:C R):C R:=⟨p.re,-p.im⟩
def hol (p q:Z R):C R:=⟨p.x.dot q.x-p.y.dot q.y,p.x.dot q.y+p.y.dot q.x⟩
def herm (p q:Z R):C R:=⟨p.x.dot q.x+p.y.dot q.y,p.x.dot q.y-p.y.dot q.x⟩
def crossZ (m:V R)(q:Z R):Z R:=⟨m.cross q.x,m.cross q.y⟩
def response (p:Z R)(m:V R)(q:Z R):C R:=
 let a:=herm p (crossZ m q)
 ⟨2*a.im,-2*a.re⟩
private theorem extC (p q:C R)(a:p.re=q.re)(b:p.im=q.im):p=q:=by
 cases p;cases q;simp_all
def contribution (p q w:Z R):C R:=minus (times (bar (hol w p)) (hol w q)) (times (herm p w) (herm w q))
theorem actual_insert (p q w:Z R):
 contribution p q w=response p (w.x.cross w.y) q:=by
 apply extC <;> dsimp [contribution,response,minus,times,bar,herm,hol,crossZ,V.dot,V.cross] <;>grind
theorem current_add (p q:Z R)(m n:V R):
 response p (m.plus n) q=plus (response p m q) (response p n q):=by
 apply extC <;> dsimp [response,herm,plus,crossZ,V.dot,V.cross,V.plus] <;>grind
def charge : List (Z R)→V R
 | []=>V.zero
 | w::ws=>(w.x.cross w.y).plus (charge ws)
def defect (p q:Z R):List (Z R)→C R
 | []=>⟨0,0⟩
 | w::ws=>plus (contribution p q w) (defect p q ws)
theorem full_defect (p q:Z R)(ws:List (Z R)):defect p q ws=response p (charge ws) q:=by
 induction ws with
 | nil=>apply extC <;> dsimp [defect,charge,response,herm,crossZ,V.dot,V.cross,V.zero] <;>grind
 | cons w ws ih=>rw [defect,charge,current_add,actual_insert,ih]
theorem closed_gram (p q:Z R)(ws:List (Z R))(gauss:charge ws=V.zero):
 defect p q ws=⟨0,0⟩:=by
 rw [full_defect,gauss]
 apply extC <;> dsimp [response,herm,crossZ,V.dot,V.cross,V.zero] <;>grind
theorem recover_real (p q:Z R):
 (herm p q).re+(hol p q).re=2*p.x.dot q.x ∧
 (herm p q).re-(hol p q).re=2*p.y.dot q.y ∧
 (hol p q).im+(herm p q).im=2*p.x.dot q.y ∧
 (hol p q).im-(herm p q).im=2*p.y.dot q.x:=by dsimp [herm,hol];grind
#print axioms actual_insert
#print axioms full_defect
#print axioms closed_gram
#print axioms recover_real
end LQG.Kinematics.HallClosedGram
