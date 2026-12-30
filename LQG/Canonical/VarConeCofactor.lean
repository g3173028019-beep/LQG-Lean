import LQG.Canonical.VarAnisotropicChild
import LQG.Canonical.VarAnisotropicSlopes
/-! Subsequent graph-changing directions have no new tetrahedral
balance with four positive weights. Track the actual signed linear
relation under **transversely projected** child rays, the scheme used
for the finite regular tetrahedral parent. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def except (i:Ray)(x:Ray→R):R:=four (fun j=>if i=j then 0 else x j)
theorem remove (i:Ray)(x:Ray→R):except i x=four x-x i:=by
  cases i <;> simp only [except,four,reduceCtorEq,ite_false,ite_true] <;>grind
def central (s:R)(i:Ray)(x c:Ray→R):R:=s*x i-except i (fun j=>(1-s*c j)*x j)
def raw (s c:R)(a b:V R):V R:=plus (mul (1-s*c) a) (mul s b)
def weight (s:R)(i:Ray)(x c l:Ray→R)(j:Ray):R:=
   if i=j then central s i x c else l j*x j
def child (s:R)(i:Ray)(v:Ray→V R)(c linv:Ray→R)(j:Ray):V R:=
   if i=j then v i else mul (linv j) (raw s (c j) (v i) (v j))
def balance (v:Ray→V R)(x:Ray→R):Prop:=∀k:V R→R,k=V.x ∨ k=V.y ∨ k=V.z→four (fun j=>x j*k (v j))=0
theorem central_formula (s:R)(i:Ray)(x c:Ray→R):
  central s i x c=(x i-four x)+s*(x i+except i (fun j=>c j*x j)):=by
  simp only [central,remove,four];grind
theorem projected_length (s c:R)(a b:V R)(ua:dot a a=1)(ub:dot b b=1)(eq:dot a b=c):
   dot (raw s c a b) (raw s c a b)=1+s^2*(1-c^2):=by
  unfold raw dot plus mul at *
  have u:=congrArg (fun z:R=>z*(1-s*c)^2) ua
  have v:=congrArg (fun z:R=>z*s^2) ub
  have w:=congrArg (fun z:R=>z*2*(1-s*c)*s) eq;grind

/-- Cramer's relation actually transported along the spin-graph move:
not an abstract sign transition. l is the positive raw norm, t its
inverse. For the selected axis no renormalization is made. -/
theorem preserves_balance (s:R)(i:Ray)(x c l t:Ray→R)(v:Ray→V R)
   (unit:∀j,l j*t j=1)(base:balance v x):
   balance (child s i v c t) (weight s i x c l):=by
  intro k hk
  have b:=base k hk
  have row (j:Ray)(ne:i≠j):
    weight s i x c l j * k (child s i v c t j) =
         x j*((1-s*c j)*k (v i)+s*k (v j)):=by
      simp only [weight,child,if_neg ne]
      have u:=unit j
      have v1:=congrArg (fun z:R=>z*x j*((1-s*c j)*k (v i)+s*k (v j))) u
      have co:k (mul (t j) (raw s (c j) (v i) (v j)))=t j*((1-s*c j)*k (v i)+s*k (v j)):=by
        rcases hk with F|F|F <;>subst k <;>rfl
      rw [co];grind
  have same:weight s i x c l i * k (child s i v c t i)=central s i x c*k (v i):=by simp [weight,child]
  have mulB:=congrArg (fun z:R=>s*z) b
  cases i <;> simp only [four] at b mulB ⊢ <;>rw [same] <;>
    repeat' first |rw [row _ (by decide)] 
  all_goals
    dsimp only [central,except,four]
    simp only [reduceCtorEq,ite_true,ite_false]
    grind
#print axioms projected_length
#print axioms preserves_balance
end LQG.Canonical.VarReadout.Cofactor
