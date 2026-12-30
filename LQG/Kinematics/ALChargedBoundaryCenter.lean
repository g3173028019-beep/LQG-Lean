import Std.Tactic
/-! Multiply the actual vertex Gauss center constraints in a
finite spatial region. Loops with coincident endpoints contribute
twice; charges at distinct marked sites are not identified. When
every edge through the physical interface is subdivided, the
remaining parity is precisely its one-ended boundary electric flux. -/
namespace LQG.Kinematics.ChargedCut
variable {V:Type}[DecidableEq V]
structure Link (V:Type) where
 s:V
 t:V
 odd:Bool
def sum {X:Type}(w:X→Bool):List X→Bool | []=>false | x::xs=>w x ^^ sum w xs
private theorem xor4 (a b c d:Bool):((a^^b)^^(c^^d))=((a^^c)^^(b^^d)):=by
 cases a <;>cases b <;>cases c <;>cases d <;>rfl
theorem split {X:Type}(u v:X→Bool)(xs:List X):
 sum (fun x=>u x ^^ v x) xs=(sum u xs ^^ sum v xs):=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [sum,ih];exact xor4 .. 
theorem exchange {X Y:Type}(f:X→Y→Bool)(xs:List X)(ys:List Y):
 sum (fun x=>sum (f x) ys) xs=sum (fun y=>sum (fun x=>f x y) xs) ys:=by
 induction xs with
 | nil=>induction ys with | nil=>rfl | cons y ys h=>simp only [sum] at *;rw [←h];rfl
 | cons x xs ih=>simp only [sum,ih,split]
def hit (p:V)(b:Bool)(v:V):Bool:=if v=p then b else false
theorem zero {X:Type}(xs:List X):sum (fun _=>false) xs=false:=by induction xs with | nil=>rfl | cons x xs h=>rw [sum,h];rfl
theorem hit_read (p:V)(b:Bool)(xs:List V)(once:xs.Nodup):
 sum (hit p b) xs=if p∈xs then b else false:=by
 induction xs with
 | nil=>simp [sum]
 | cons x xs ih=>
   obtain ⟨nx,nd⟩:=List.nodup_cons.mp once
   by_cases h:x=p
   · subst x;rw [sum,ih nd,ite_eq_right nx];simp [hit]
   · rw [sum,ih nd];simp [hit,h,Ne.symm h]
def edgeAt (v:V)(e:Link V):Bool:=hit e.s e.odd v ^^ hit e.t e.odd v
def through (inside:List V)(e:Link V):Bool:=
 (if e.s∈inside then e.odd else false) ^^ (if e.t∈inside then e.odd else false)
theorem endpoint_cancellation (inside:List V)(e:Link V):
 through inside e=if (decide (e.s∈inside) ^^ decide (e.t∈inside)) then e.odd else false:=by
 by_cases a:e.s∈inside <;>by_cases b:e.t∈inside <;>simp [through,a,b]
theorem physical_gauss_cut (inside:List V)(uniq:inside.Nodup)(edges:List (Link V))(matter:V→Bool)
 (localG:∀v∈inside,matter v=sum (edgeAt v) edges):
 sum matter inside=sum (through inside) edges:=by
 have congr {X:Type}(f g:X→Bool)(xs:List X)(eq:∀x∈xs,f x=g x):sum f xs=sum g xs:=by
   induction xs with
   | nil=>rfl
   | cons x xs ih=>rw [sum,sum,eq x (by simp),ih (fun y h=>eq y (by simp [h]))]
 rw [congr matter _ inside localG,exchange]
 apply congr;intro e _
 change sum (fun v=>hit e.s e.odd v ^^ hit e.t e.odd v) inside=_
 rw [split,hit_read _ _ _ uniq,hit_read _ _ _ uniq];rfl
#print axioms endpoint_cancellation
#print axioms physical_gauss_cut
end LQG.Kinematics.ChargedCut
