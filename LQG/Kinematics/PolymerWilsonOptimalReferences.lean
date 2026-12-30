import LQG.Kinematics.PolymerWilsonDistinguishabilityBudget
/-! These two physical families attain the distinct resource bounds.
A coherent one-loop W state detects replacement of all three arcs at
one quantum, but not every individual arc. A coherent all-empty/all-full
cat resolves single arcs at exactly the independent budget. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy
open Lean.Grind
open Fund (Haar)
open Flux (Port)
open LQG.Kinematics.Matter.Detours.Rig
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def unitMarks:List Pattern:=[⟨true,false,false⟩,⟨false,true,false⟩,⟨false,false,true⟩]
def fullMarks:List Pattern:=[empty,⟨true,true,true⟩]
def catCoef (emptyZ fullZ:Z R)(q:Pattern):Z R:=if q=empty then emptyZ else fullZ
theorem one_superposition (M:Haar R)(j:Choice)(u v:Port→Spin R)(z:Z R)(w:R)(unit:3*coefNorm z=1):
 let Zs:=fun _:Pattern=>z
 packet M j none unitMarks u v Zs=1 ∧
 (∀p,3*packet M j (some p) unitMarks u v Zs=2) ∧
 allCopies M j unitMarks u v Zs=0 ∧ energy w unitMarks Zs=w:=by
 dsimp only
 have nd:unitMarks.Nodup:=by decide
 simp only [spectrum M j _ unitMarks u v _ nd,vac_overlap M j unitMarks nd]
 constructor
 · dsimp [unitMarks,fold,mask];grind
 · constructor
   · intro p;cases p <;> dsimp [unitMarks,fold,mask,use] <;> grind
   · constructor <;> dsimp [vacuum,energy,unitMarks,fold,expense,mark,empty] <;> grind
theorem dark_and_full (M:Haar R)(j:Choice)(u v:Port→Spin R)(a b:Z R)(w:R):
 let zz:=catCoef a b
 packet M j none fullMarks u v zz=coefNorm a+coefNorm b ∧
 (∀p,packet M j (some p) fullMarks u v zz=coefNorm a) ∧
 allCopies M j fullMarks u v zz=coefNorm a ∧ energy w fullMarks zz=3*w*coefNorm b:=by
 dsimp only
 have nd:fullMarks.Nodup:=by decide
 simp only [spectrum M j _ fullMarks u v _ nd,vac_overlap M j fullMarks nd]
 constructor
 · dsimp [fullMarks,fold,mask,catCoef,empty];grind
 · constructor
   · intro p;cases p <;> dsimp [fullMarks,fold,mask,use,catCoef,empty] <;> grind
   · constructor <;> dsimp [vacuum,energy,fullMarks,fold,expense,mark,catCoef,empty] <;> grind
/-- For unit norm, demanding zero single-edge overlap is exactly three
quanta here; detecting a collective change with certainty is cheaper. -/
theorem zero_singles (M:Haar R)(j:Choice)(u v:Port→Spin R)(L:List Pattern)(nd:L.Nodup)(z:Pattern→Z R)(w:R)
 (n:packet M j none L u v z=1)(all:∀p,packet M j (some p) L u v z=0):energy w L z=3*w:=by
 have b:=observed_budget M j L nd u v z w
 change energy w L z+w*(_+_+_)=3*w*packet M j none L u v z at b
 dsimp only at b;rw [all .a,all .b,all .c,n] at b;grind
#print axioms one_superposition
#print axioms dark_and_full
#print axioms zero_singles
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy
