import LQG.Canonical.VarConeCofactor
/-! One minority cofactor retains the identity of the *first* axis
even when the next conical move chooses a different axis. Explicit
smallness is relative to the present margins, not uniform in
arbitrarily thin parent tetrahedra. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def ideal (i:Ray)(x:Ray→R)(j:Ray):R:=if i=j then x i-four x else x j
private theorem ideal_sum(i:Ray)(x:Ray→R):four (ideal i x)=0:=by
  cases i <;>simp only [four,ideal,reduceCtorEq,ite_false,ite_true] <;>grind
private theorem exceptBox (i:Ray)(x:Ray→R)(K:R)(h:∀j,box (x j) K):box (except i x) (3*K):=by
  have a:=h .a;have b:=h .b;have c:=h .c;have d:=h .d
  unfold box at *;cases i <;>simp only [except,four,reduceCtorEq,ite_false,ite_true] <;>grind
theorem projected_norm (s c l:R)(sp:0≤s)(cb:box c 1)(lp:0≤l)(eq:l^2=1+s^2*(1-c^2)):
    box (l-1) s:=by
  unfold box at *
  have p:=OrderedRing.mul_nonneg (show 0≤1-c by grind) (show 0≤1+c by grind)
  have z:=OrderedRing.mul_nonneg sp sp
  have t:=OrderedRing.mul_nonneg z (show 0≤1-c^2 by grind)
  have w:=OrderedRing.mul_nonneg z (show 0≤c^2 from OrderedRing.sq_nonneg)
  have lo:1≤l:=by
     apply Classical.byContradiction;intro bad
     have n:=OrderedRing.mul_pos (show 0<1-l by grind) (show 0<1+l by grind);grind
  have hi:l≤1+s:=by
     apply Classical.byContradiction;intro bad
     have n:=OrderedRing.mul_pos (show 0<l-1-s by grind) (show 0<l+1+s by grind);grind
  grind

theorem moved (i:Ray)(s K:R)(x c l:Ray→R)(sp:0≤s)(s1:s≤1)(K0:0≤K)
   (xx:∀j,box (x j) K)(cc:∀j,box (c j) 1)(ll:∀j,box (l j-1) s):
   (∀j,box (weight s i x c l j-ideal i x j) (4*K*s)) ∧
   (∀j,box (weight s i x c l j) (8*K)) ∧ box (four (weight s i x c l)) (16*K*s):=by
  have z:=OrderedRing.mul_nonneg sp K0
  have k:=OrderedRing.mul_le_mul_of_nonneg_right s1 K0
  have a:=exceptBox i (fun j=>c j*x j) K (fun j=>by
     have p:=mulBox (cc j) (xx j);unfold box at *;grind)
  have b:=addBox (xx i) a
  have d:=mulBox (show box s s by unfold box;grind) b
  have del (j):box (weight s i x c l j-ideal i x j) (4*K*s):=by
    by_cases eq:i=j
    · subst j;simp only [weight,ideal,ite_true,central_formula];unfold box at *;grind
    · have p:=mulBox (ll j) (xx j);simp only [weight,ideal,if_neg eq];unfold box at *;grind
  have cap (j):box (weight s i x c l j) (8*K):=by
    have de:=del j
    by_cases eq:i=j
    · subst j;have pr:=exceptBox i x K xx;rw [remove] at pr
      simp only [ideal,ite_true] at de;unfold box at *;grind
    · simp only [ideal,if_neg eq] at de;have pr:=xx j;unfold box at *;grind
  refine ⟨del,cap,?_⟩
  have p:=del .a;have q:=del .b;have r:=del .c;have u:=del .d
  have w:=ideal_sum i x;unfold four box at *;grind

def signRead (root j:Ray)(a:R):R:=if root=j then -a else a
/-- m is a strict nonzero margin; the small residual sum is forced by
the new unit tangents becoming almost parallel to the previous axis. -/
structure Chamber (root:Ray)(x:Ray→R)(m K:R):Prop where
  margin:0<m
  bounded:∀j,box (x j) K
  sign:∀j,m≤signRead root j (x j)
  narrow:box (4*four x) m

private theorem chamber_sum {S m K s half:R}(h:box S (16*K*s))(tiny:128*K*s≤m)(twice:2*half=m):
      box (4*S) half:=by unfold box at *;grind
theorem first (i:Ray)(s m K half:R)(x c l:Ray→R)(mp:0<m)(sp:0≤s)(s1:s≤1)
   (xx:∀j,m≤x j ∧ x j≤K)(cc:∀j,box (c j) 1)(ll:∀j,box (l j-1) s)
   (tiny:128*K*s≤m)(twice:2*half=m):Chamber i (weight s i x c l) half (8*K):=by
  have pp:=xx .a;have kp:0≤K:=by grind
  have cap (j):box (x j) K:=by have t:=xx j;unfold box;grind
  have z:=moved i s K x c l sp s1 kp cap cc ll
  refine ⟨by grind,z.2.1,?_,chamber_sum z.2.2 tiny twice⟩
  intro j;have de:=z.1 j
  have r:=xx .a;have b:=xx .b;have c0:=xx .c;have d:=xx .d
  by_cases eq:i=j
  · subst j;simp only [signRead,ideal,ite_true] at *
    unfold box at de;cases i <;> unfold four at de <;>grind
  · simp only [ideal,if_neg eq] at de;simp only [signRead,if_neg eq]
    have a:=xx j;unfold box at de;grind

theorem next (root i:Ray)(s m K half:R)(x c l:Ray→R)(prev:Chamber root x m K)
    (sp:0≤s)(s1:s≤1)(cc:∀j,box (c j) 1)(ll:∀j,box (l j-1) s)
    (tiny:128*K*s≤m)(twice:2*half=m):Chamber root (weight s i x c l) half (8*K):=by
  have pp:=prev.bounded .a;have kp:0≤K:=by unfold box at pp;grind
  have z:=moved i s K x c l sp s1 kp prev.bounded cc ll
  have mp:=prev.margin;have su:=prev.narrow
  refine ⟨by grind,z.2.1,?_,chamber_sum z.2.2 tiny twice⟩
  intro j;have de:=z.1 j;have sig:=prev.sign j
  by_cases e:i=j <;> by_cases f:root=j <;>
     simp only [ideal,signRead,e,f,ite_true,ite_false] at * <;> unfold box at de su <;>grind

#print axioms first
#print axioms next
end LQG.Canonical.VarReadout.Cofactor
