import LQG.Kinematics.AnalyticMeshKolmogorovCertificate
/-! Compile the original (possibly multiply overlapping) path queries
themselves to honest finite SU(2) word expressions. This supplies the
observable syntax and its pointwise evaluation, rather than postulating
measurability of an arbitrary function of a common chart. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.HaarCircuit
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
attribute [local instance] Classical.propDecidable
inductive Expr:Nat→Type
 | one (n:Nat):Expr n
 | head (n:Nat):Expr (n+1)
 | tail {n:Nat}:Expr n→Expr (n+1)
 | mul {n:Nat}:Expr n→Expr n→Expr n
 | inv {n:Nat}:Expr n→Expr n
variable {R:Type} [Field R]
def value {n:Nat}:Expr n→Tuple (Spin R) n→Spin R
 | .one _,_=>1 | .head _,x=>x.1 | .tail q,x=>value q x.2
 | .mul a b,x=>value a x*value b x | .inv a,x=>(value a x)⁻¹
def findExpr {K O:Type}(label:O→K):(xs:List O)→K→Expr xs.length
 | [],_=>.one 0
 | v::vs,k=>if k=label v then .head vs.length else .tail (findExpr label vs k)
theorem find_corr {K O:Type}(label:O→K)(xs:List O)(k:K)(data:Tuple (Spin R) xs.length):
 value (findExpr label xs k) data=fill label 1 xs data k:=by
 induction xs with
 | nil=>rfl
 | cons a as ih=>
   by_cases h:k=label a
   · simp only [findExpr,fill,if_pos h,value]
   · simp only [findExpr,fill,if_neg h,value];exact ih _
def wordExpr {K O:Type}(label:O→K)(xs:List O):SignedWord K→Expr xs.length
 | []=>.one _
 | (k,b)::w=>.mul (if b then findExpr label xs k else .inv (findExpr label xs k)) (wordExpr label xs w)
theorem word_corr {K O:Type}(label:O→K)(xs:List O)(w:SignedWord K)(z:Tuple (Spin R) xs.length):
 value (wordExpr label xs w) z=evalWord (fill label 1 xs z) w:=by
 induction w with
 | nil=>rfl
 | cons e w ih=>
   obtain ⟨k,b⟩:=e;change value (wordExpr label xs ((k,b)::w)) z=signed b (fill label 1 xs z k)*evalWord _ w
   cases b <;> simp only [wordExpr,Bool.false_eq_true,if_true,if_false,value,find_corr,ih,signed]
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def queryExpr {ps:List (Input R)}(D:Chart ps)(p:Input R)(hp:p∈ps):Expr (dim D):=
 wordExpr Occurrence.key (basis D) (traceWord (D.tree p hp))
theorem query_corr {ps:List (Input R)}(D:Chart ps)(p:Input R)(hp:p∈ps)(z:Tuple (Spin R) (dim D)):
 value (queryExpr D p hp) z=observable D z p hp:=
 (word_corr Occurrence.key (basis D) (traceWord (D.tree p hp)) z).trans (tree_word (bank D z) (D.tree p hp))
#print axioms query_corr
end LQG.Kinematics.AnalyticMesh.HaarCircuit
