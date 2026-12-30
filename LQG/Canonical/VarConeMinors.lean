import LQG.Canonical.VarConeChamber
/-! Bind the signed chamber variable to the ACTUAL oriented triple
determinants multiplying the four Gauss-related triple grasps. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def minor (v:Ray→V R):Ray→R
  | .a=>triple (v .b) (v .c) (v .d)
  | .b=> -triple (v .a) (v .c) (v .d)
  | .c=>triple (v .a) (v .b) (v .d)
  | .d=> -triple (v .a) (v .b) (v .c)
def regular(v:Ray→V R):Prop:=∀k,minor v k≠0
private theorem mixed (v:Ray→V R)(x:Ray→R)(bx:balance v x)(p q:V R):
   four (fun i=>x i*triple (v i) p q)=0:=by
  have a:=bx V.x (Or.inl rfl);have b:=bx V.y (Or.inr (Or.inl rfl));have c:=bx V.z (Or.inr (Or.inr rfl))
  have m:=congrArg (fun z:R=>z*(p.y*q.z-p.z*q.y)) a
  have n:=congrArg (fun z:R=>z*(p.x*q.z-p.z*q.x)) b
  have s:=congrArg (fun z:R=>z*(p.x*q.y-p.y*q.x)) c
  unfold four at *;unfold triple;grind
private theorem swap (a b c:V R):triple a b c= -triple b a c:=by unfold triple;grind

theorem cofactor_ratio (v:Ray→V R)(x:Ray→R)(bx:balance v x)(i:Ray):
    x .a*minor v i=x i*minor v .a:=by
  cases i with
  | a=>rfl
  | b=>have m:=mixed v x bx (v .c) (v .d)
       simp only [four,repeat_left,repeat_right,minor] at *;grind
  | c=>have m:=mixed v x bx (v .b) (v .d)
       have s:=swap (v .c) (v .b) (v .d)
       simp only [four,repeat_left,repeat_right,minor] at *;grind
  | d=>have m:=mixed v x bx (v .b) (v .c)
       have s:=tri_cycle (v .d) (v .b) (v .c)
       simp only [four,repeat_left,repeat_right,minor] at *;grind

def cert (i k:Ray)(t:Ray→R):R:=
 let b:=fun j=>if j=i ∨ j=k then 1 else t j
 b .a*b .b*b .c*b .d
theorem retained (s:R)(i k:Ray)(ne:i≠k)(v:Ray→V R)(c t:Ray→R):
    minor (child s i v c t) k=s^2*cert i k t*minor v k:=by
  cases i <;>cases k <;> first | exact False.elim (ne rfl) | skip
  all_goals simp only [minor,child,cert,reduceCtorEq,or_false,false_or,or_true,true_or,ite_true,ite_false]
  all_goals unfold triple raw plus mul;grind
private theorem nzmul (a b:R)(na:a≠0)(nb:b≠0):a*b≠0:=by
  intro z;have t:=congrArg (fun y:R=>y*b⁻¹) z
  have k:=congrArg (fun y:R=>a*y) (Field.mul_inv_cancel nb);grind
theorem at_least_one (s:R)(i:Ray)(v:Ray→V R)(c t:Ray→R)(sp:0<s)(tp:∀j,0<t j)(reg:regular v):
     ∃k,minor (child s i v c t) k≠0:=by
  let k:Ray:=if i=.a then .b else .a
  have ne:i≠k:=by cases i <;>decide
  have kp (j):0<(if j=i ∨ j=k then (1:R) else t j):=by split <;>grind
  have pc:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (kp .a) (kp .b)) (kp .c)) (kp .d)
  have ps:0<s^2:=by have h:=OrderedRing.mul_pos sp sp;grind
  refine ⟨k,?_⟩;rw [retained s i k ne]
  exact nzmul _ _ (Preorder.ne_of_gt (OrderedRing.mul_pos ps pc)) (reg k)

theorem genuine_scale (v:Ray→V R)(x:Ray→R)(bx:balance v x)(all:∀j,x j≠0)(one:∃k,minor v k≠0):
   ∃r:R,r≠0 ∧ ∀j,minor v j=r*x j:=by
  obtain ⟨k,hk⟩:=one
  have q:=cofactor_ratio v x bx k
  have m:minor v .a≠0:=by
    intro z;rw [z] at q;have bad:=nzmul _ _ (all .a) hk;grind
  have inv:=Field.mul_inv_cancel (all .a)
  have ni:(x .a)⁻¹≠0:=by intro z;rw [z] at inv;grind
  refine ⟨minor v .a*(x .a)⁻¹,nzmul _ _ m ni,?_⟩
  intro j;have p:=congrArg (fun a:R=>a*(x .a)⁻¹) (cofactor_ratio v x bx j)
  have c:=congrArg (fun a:R=>a*minor v j) inv;grind
theorem regular_from_relation (v:Ray→V R)(x:Ray→R)(bx:balance v x)(all:∀j,x j≠0)(one:∃k,minor v k≠0):
   regular v:=by
  obtain ⟨r,rp,h⟩:=genuine_scale v x bx all one;intro k;rw [h];exact nzmul _ _ rp (all k)
#print axioms retained
#print axioms genuine_scale
end LQG.Canonical.VarReadout.Cofactor
