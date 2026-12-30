import Std
namespace LQG.Canonical.FusionLoopBiorthogonal
open Lean.Grind Std
variable {R:Type} [Field R]
def dt : Nat→(Nat→R)→(Nat→R)→R
 | 0,_,_=>0
 | d+1,u,v=>dt d u v+u d*v d
def bi (d n:Nat)(a b:Nat→Nat→R)(z:R):Prop := ∀ i j, i<n → j<n → dt d (a i) (b j)=(if i=j then z else 0)
theorem subcol (d:Nat)(u v w:Nat→R)(s:R):dt d u (fun k=>v k-s*w k)=dt d u v-s*dt d u w := by
 induction d with
 | zero=>dsimp [dt];grind
 | succ d ih=>simp only [dt,ih];grind
def sk (p i:Nat):Nat := if i<p then i else i+1
theorem skNe (p i:Nat):sk p i≠p := by unfold sk;split <;> omega
theorem skInj (p i j:Nat)(e:sk p i=sk p j):i=j := by unfold sk at e; split at e <;> split at e <;> omega
theorem skLt (p i n:Nat)(hp:p<n)(hi:i<n-1):sk p i<n := by unfold sk;split <;> omega
theorem rankBound (d n:Nat)(a b:Nat→Nat→R)(z:R)(nz:z≠0)(h:bi d n a b z):n≤d := by
 classical
 induction d generalizing n a b with
 | zero =>
   by_cases p:0<n
   · have u:=h 0 0 p p
     have ez:z=0:=by simpa [dt] using u.symm
     exact False.elim (nz ez)
   · omega
 | succ d ih =>
   by_cases ok:n≤d+1
   · exact ok
   · have many:d<n-1:=by omega
     by_cases found:∃p, p<n ∧ b p d≠0
     · obtain ⟨p,pn,bnz⟩:=found
       let sc:=fun j=>b (sk p j) d*(b p d)⁻¹
       let c:=fun j k=>b (sk p j) k-sc j*b p k
       have end0 (j:Nat):c j d=0:=by
         have u:=Field.inv_mul_cancel bnz
         have q:=congrArg (fun v:R=>b (sk p j) d*v) u
         dsimp [c,sc];grind
       have reduced:bi d (n-1) (fun i=>a (sk p i)) c z:=by
         intro i j hi hj
         have pi:=skLt p i n pn hi
         have pj:=skLt p j n pn hj
         have f:dt (d+1) (a (sk p i)) (c j)=(if i=j then z else 0):=by
           change dt (d+1) (a (sk p i)) (fun k=>b (sk p j) k-sc j*b p k)=_
           rw [subcol,h _ _ pi pj,h _ _ pi pn]
           by_cases e:i=j
           · subst j; simp [skNe] <;> grind
           · have ne:sk p i≠sk p j:=fun eq=>e (skInj p i j eq)
             simp [e,ne,skNe] <;> grind
         change dt d (a (sk p i)) (c j)+a (sk p i) d*c j d=_ at f
         rw [end0] at f;grind
       have small:=ih (n:=n-1) (a:=fun i=>a (sk p i)) (b:=c) reduced
       omega
     · have reduced:bi d (n-1) a b z:=by
         intro i j hi hj
         have pi:i<n:=by omega
         have pj:j<n:=by omega
         have bj:b j d=0:=by
           by_cases zz:b j d=0
           · exact zz
           · exact False.elim (found ⟨j,pj,zz⟩)
         have f:=h i j pi pj
         change dt d (a i) (b j)+a i d*b j d=_ at f
         rw [bj] at f;grind
       have small:=ih (n:=n-1) (a:=a) (b:=b) reduced
       omega
theorem noCutoffRoot (d:Nat)(a b:Nat→Nat→R)(z:R)(nz:z≠0):¬bi d (d+1) a b z := by
 intro h;have bound:=rankBound d (d+1) a b z nz h;omega
#print axioms rankBound
#print axioms noCutoffRoot
end LQG.Canonical.FusionLoopBiorthogonal
