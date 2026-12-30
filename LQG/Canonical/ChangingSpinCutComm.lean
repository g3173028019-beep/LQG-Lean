import LQG.Canonical.ChangingSpinConfinement
/-! Graph commutator for a spin cutoff. The two oriented halves are the
actual raising/annihilating edges of the ordered finite cone; the
diagonal cancels exactly. The estimate is independent of graph depth. -/
namespace LQG.Canonical.SpinTail
open Lean.Grind Std ConePencil SpinForm
variable {S R:Type} [Field R]
def label (next:S→Bool→S) : (n:Nat)→S→V n→S
 | _,s,.root=>s
 | n+1,s,.child b p=>label next n (next s b) p
def diag (next:S→Bool→S)(χ:S→R)(n:Nat)(s:S)(f:V n→R)(p:V n) : R :=
 χ (label next n s p)*f p
def out (next:S→Bool→S)(w:S→Bool→R) : (n:Nat)→S→(V n→R)→V n→R
 | 0,_,_,.root => 0
 | _+1,s,f,.root => w s true*f (.child true .root)+w s false*f (.child false .root)
 | n+1,s,f,.child b p => out next w n (next s b) (fun q=>f (.child b q)) p
def inc (next:S→Bool→S)(w:S→Bool→R) : (n:Nat)→S→(V n→R)→R→V n→R
 | _,_,_,h,.root=>h
 | n+1,s,f,_,.child b p=>inc next w n (next s b) (fun q=>f (.child b q)) (w s b*f .root) p
def edge (next:S→Bool→S)(a:S→Bool→R)(χ:S→R)(s:S)(b:Bool):R:=a s b*(χ (next s b)-χ s)
theorem inc_seed (next:S→Bool→S)(w:S→Bool→R)(n:Nat)(s:S)(f:V n→R)(h:R)(p:V n):
 inc next w n s f h p=inc next w n s f 0 p+spike h p:=by
 cases p <;>simp [inc,spike] <;>grind
/-- Commutator H χ - χ H at every physical graph ket. -/
theorem true_comm (next:S→Bool→S)(v:S→R)(a:S→Bool→R)(χ:S→R)(n:Nat)
 (s:S)(f:V n→R)(p:V n):
 -pencil next v a n s (diag next χ n s f) p+
 diag next χ n s (pencil next v a n s f) p=
 out next (edge next a χ) n s f p-inc next (edge next a χ) n s f 0 p:=by
 induction n generalizing s with
 | zero=>cases p;simp [pencil,diag,label,out,inc];grind
 | succ n ih=>
   cases p with
   | root=>simp [pencil,diag,label,out,inc,edge];grind
   | child b p=>
     let h:=fun q:V n=>f (.child b q)
     have z:=ih (next s b) h p
     change -(pencil next v a n (next s b) (diag next χ n (next s b) h) p - spike (a s b*(χ s*f .root)) p) + χ (label next n (next s b) p)*(pencil next v a n (next s b) h p - spike (a s b*f .root) p) = out next (edge next a χ) n (next s b) h p-inc next (edge next a χ) n (next s b) h (edge next a χ s b*f .root) p
     rw [inc_seed next (edge next a χ) n (next s b) h (edge next a χ s b*f .root) p]
     have corr:spike (a s b*(χ s*f .root)) p-χ (label next n (next s b) p)*spike (a s b*f .root) p= -spike (edge next a χ s b*f .root) p:=by
       cases p <;>simp only [spike,label,edge] <;>grind
     change -pencil next v a n (next s b) (diag next χ n (next s b) h) p+χ (label next n (next s b) p)*pencil next v a n (next s b) h p=out next (edge next a χ) n (next s b) h p-inc next (edge next a χ) n (next s b) h 0 p at z
     grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
abbrev m2(n:Nat)(f:V n→R):R:=pointSum n (fun p=>(f p)^2)
theorem m2pos(n:Nat)(f:V n→R):0≤m2 n f:=by
 induction n with
 | zero=>exact OrderedRing.sq_nonneg
 | succ n ih=>have x:=ih (fun p=>f (.child true p));have y:=ih (fun p=>f (.child false p))
              have z:0≤(f .root)^2:=OrderedRing.sq_nonneg
              change 0≤(f .root)^2+_+_;grind
theorem two_sq (x y:R):(x+y)^2≤2*(x^2+y^2):=by
 have q:0≤(x-y)^2:=OrderedRing.sq_nonneg;grind
theorem edge_sq(B u x:R)(e:u^2≤B^2):(u*x)^2≤B^2*x^2:=by
 have t:=OrderedRing.mul_le_mul_of_nonneg_right e (OrderedRing.sq_nonneg (a:=x));grind
theorem out_bound (next:S→Bool→S)(w:S→Bool→R)(B:R)(hb:∀s b,(w s b)^2≤B^2)
 (n:Nat)(s:S)(f:V n→R):
 m2 n (out next w n s f) ≤ 2*B^2*(m2 n f-(f .root)^2):=by
 induction n generalizing s with
 | zero=>simp [m2,pointSum,out];grind
 | succ n ih=>
   let h:=fun b:Bool=>fun q:V n=>f (.child b q)
   have x:=ih (next s true) (h true);have y:=ih (next s false) (h false)
   have p:=two_sq (w s true*(h true .root)) (w s false*(h false .root))
   have a:=edge_sq B (w s true) (h true .root) (hb s true)
   have b:=edge_sq B (w s false) (h false .root) (hb s false)
   change (_+_)^2 + m2 n (out next w n (next s true) (h true))+
       m2 n (out next w n (next s false) (h false)) ≤
       2*B^2*((f .root)^2+m2 n (h true)+m2 n (h false)-(f .root)^2)
   dsimp only [h] at *;grind
theorem inc_bound (next:S→Bool→S)(w:S→Bool→R)(B:R)(hb:∀s b,(w s b)^2≤B^2)
 (n:Nat)(s:S)(f:V n→R)(h:R):
 m2 n (inc next w n s f h) ≤ h^2+2*B^2*m2 n f:=by
 induction n generalizing s h with
 | zero=>
   have t:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=B)) (OrderedRing.sq_nonneg (a:=f .root))
   simp [m2,pointSum,inc];grind
 | succ n ih=>
   let F:=fun b:Bool=>fun q:V n=>f (.child b q)
   have x:=ih (next s true) (F true) (w s true*f .root)
   have y:=ih (next s false) (F false) (w s false*f .root)
   have a:=edge_sq B (w s true) (f .root) (hb s true)
   have b:=edge_sq B (w s false) (f .root) (hb s false)
   change h^2+ m2 n (inc next w n (next s true) (F true) (w s true*f .root))+
     m2 n (inc next w n (next s false) (F false) (w s false*f .root)) ≤
     h^2+2*B^2*((f .root)^2+m2 n (F true)+m2 n (F false))
   grind
theorem diff_bound (n:Nat)(f h:V n→R):
 m2 n (fun p=>f p-h p)≤2*(m2 n f+m2 n h):=by
 induction n with
 | zero=>have v:=two_sq (f .root) (-h .root);change (_-_)^2≤_;simp only [m2,pointSum] at *;grind
 | succ n ih=>
   have x:=ih (fun p=>f (.child true p)) (fun p=>h (.child true p))
   have y:=ih (fun p=>f (.child false p)) (fun p=>h (.child false p))
   have v:=two_sq (f .root) (-h .root)
   change (_-_)^2+_+_≤2*((_^2+_+_)+(_^2+_+_));grind
/-- Norm squared ≤8B² for the actual signed, and not radialized, commutator. -/
theorem comm_bound (next:S→Bool→S)(v:S→R)(a:S→Bool→R)(χ:S→R)(B:R)
 (hb:∀s b,(edge next a χ s b)^2≤B^2)(n:Nat)(s:S)(f:V n→R):
 m2 n (fun p=> -pencil next v a n s (diag next χ n s f) p+
 diag next χ n s (pencil next v a n s f) p) ≤ 8*B^2*m2 n f:=by
 have eq:(fun p:V n=> -pencil next v a n s (diag next χ n s f) p + diag next χ n s (pencil next v a n s f) p)=(fun p=>out next (edge next a χ) n s f p - inc next (edge next a χ) n s f 0 p):=funext (true_comm next v a χ n s f)
 rw [eq]
 have o:=out_bound next (edge next a χ) B hb n s f
 have i:=inc_bound next (edge next a χ) B hb n s f 0
 have d:=diff_bound n (out next (edge next a χ) n s f) (inc next (edge next a χ) n s f 0)
 have z:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=B)) (OrderedRing.sq_nonneg (a:=f .root))
 grind
#print axioms true_comm
#print axioms comm_bound
end LQG.Canonical.SpinTail
