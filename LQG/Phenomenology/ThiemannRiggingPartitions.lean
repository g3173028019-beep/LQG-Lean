import Std

/-! # Continuum-ready quadratures for the singular scalar mass shell
An ordered partition may have arbitrary length, placement and mesh.
The two endpoint inequalities below hold on every positive cell, so the
signed trace remainder is controlled *before* passing to a Riemann
integral. No square root, logarithm, or numerical mesh is needed by
the kernel: r will be √|z| in the real coarea formula. -/
namespace LQG.Phenomenology.TRShellCore
open Lean.Grind Std

inductive Partition (R:Type)[LT R] : R→R→Type where
| empty (a:R):Partition R a a
| step {a x b:R}(h:a<x)(tail:Partition R x b):Partition R a b

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def rightSum {a b:R}(p:Partition R a b)(F:R→R):R:=match p with
| .empty _=>0
| .step (a:=x) (x:=y) _ q=>(y-x)*F y+rightSum q F

theorem ordered {a b:R}(p:Partition R a b):a≤b:=by
  induction p with
  | empty=>exact le_refl _
  | step h _ ih=>exact le_trans (le_of_lt h) ih

/-- Signed, two-sided telescoping, valid independent of mesh. -/
theorem sum_telescope {l a b h:R}(p:Partition R a b)(A:l≤a)(B:b≤h)(F E:R→R)
    (bound:∀x y,l≤x→x<y→y≤h→-(E x-E y)≤(y-x)*F y ∧ (y-x)*F y≤E x-E y):
    -(E a-E b)≤rightSum p F ∧ rightSum p F≤E a-E b:=by
  induction p with
  | empty=>simp [rightSum];grind
  | @step a y b p q ih=>
    have yl:l≤y:=le_trans A (le_of_lt p)
    have yb:y≤h:=le_trans (ordered q) B
    have C:=bound a y A p yb
    have T:=ih yl B
    simp only [rightSum]
    constructor <;> grind

theorem inverse_cell {x y:R}(X:0<x)(H:x≤y):
    (y-x)/(y*y)≤1/x-1/y:=by
  have Y:=Preorder.lt_of_lt_of_le X H
  have XI:(1/x)*x=1:=Field.div_mul_cancel (Preorder.ne_of_gt X)
  have YI:(1/y)*y=1:=Field.div_mul_cancel (Preorder.ne_of_gt Y)
  have YY:(y-x)/(y*y)*(y*y)=y-x:=Field.div_mul_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos Y Y))
  have S:=OrderedRing.sq_nonneg (a:=y-x)
  rw [Semiring.pow_two] at S
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos X (OrderedRing.mul_pos Y Y))).mp
  calc _=x*((y-x)/(y*y)*(y*y)):=by grind
       _=x*(y-x):=by rw [YY]
       _≤y*y-x*y:=by grind
       _=(1/x*x)*(y*y)-(1/y*y)*(x*y):=by rw [XI,YI];grind
       _=_:=by grind

theorem interval_weight {x y v w l:R}(Y:0<y)(O:x≤y)(W:0≤w)
    (J: -l≤v ∧ v≤l)(K:(y-x)/y*l≤w):
    -w≤(y-x)*(v/y) ∧ (y-x)*(v/y)≤w:=by
  have Z:0≤y-x:=by grind
  have N:0≤(y-x)/y:=by
    rw [Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg Z (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr Y))
  have Jl:=OrderedRing.mul_le_mul_of_nonneg_left J.1 N
  have Ju:=OrderedRing.mul_le_mul_of_nonneg_left J.2 N
  simp only [Field.div_eq_mul_inv] at *
  constructor <;> grind

end LQG.Phenomenology.TRShellCore
#print axioms LQG.Phenomenology.TRShellCore.sum_telescope
#print axioms LQG.Phenomenology.TRShellCore.inverse_cell
