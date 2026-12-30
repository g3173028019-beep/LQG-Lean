import LQG.Kinematics.KSRankOneActualPhase
import LQG.Kinematics.WilsonTwoPetalMatrix
/-! Net residual magnetic charge at actual vertices, including graph
matrix elements and fundamental/dual point-local matter. No
neutral-scalar polymer frequency is erroneously counted as SU(2)
electric charge. Antisymmetrized products of the same occupied modes
retain precisely the same character. -/
namespace LQG.Kinematics.KS.OneRank.Charged
open Lean.Grind
open LQG.Kinematics.TwoPetal (M)
variable {R P E:Type}[CommRing R]
structure Endpoints (E P:Type) where
 source:E→P
 target:E→P
inductive Factor (P E:Type)
 | line (e:E)(left right:Bool)
 | matter (site:P)(dual colour:Bool)
def get (m:M R):Bool→Bool→R
 | false,false=>m.a | false,true=>m.b | true,false=>m.c | true,true=>m.d
def diagonal (z iw:R):M R:=⟨z,0,0,iw⟩
def pick (z iw:R)(c:Bool):R:=if c then iw else z
def val (A:E→M R)(ψ:P→Bool→Bool→R):Factor P E→R
 | .line e i j=>get (A e) i j | .matter v d c=>ψ v d c
def weight (es:Endpoints E P)(Z I:P→R):Factor P E→R
 | .line e i j=>pick (Z (es.source e)) (I (es.source e)) i*pick (I (es.target e)) (Z (es.target e)) j
 | .matter v d c=>pick (Z v) (I v) (xor d c)
def transformed (es:Endpoints E P)(Z I:P→R)(A:E→M R):E→M R:=fun e=>
 ((diagonal (Z (es.source e)) (I (es.source e))).prod (A e)).prod (diagonal (I (es.target e)) (Z (es.target e)))
def spinor (Z I:P→R)(ψ:P→Bool→Bool→R):P→Bool→Bool→R:=fun v d c=>pick (Z v) (I v) (xor d c)*ψ v d c
theorem factor_law (e:Endpoints E P)(Z I:P→R)(A:E→M R)(ψ:P→Bool→Bool→R)(k:Factor P E):
 val (transformed e Z I A) (spinor Z I ψ) k=weight e Z I k*val A ψ k:=by
 cases k with
 | line v i j=>cases i <;> cases j <;> dsimp [val,transformed,weight,get,pick,diagonal,M.prod] <;> grind
 | matter=>rfl
def product (f:Factor P E→R):List (Factor P E)→R | []=>1 | k::ps=>f k*product f ps
theorem network (e:Endpoints E P)(Z I:P→R)(A:E→M R)(ψ:P→Bool→Bool→R)(ks:List (Factor P E)):
 product (val (transformed e Z I A) (spinor Z I ψ)) ks=
 product (weight e Z I) ks*product (val A ψ) ks:=by
 induction ks with | nil=>dsimp [product];grind | cons q ks ih=>dsimp only [product];rw [factor_law,ih];grind
def signed (c:Bool)(t:R):R:=if c then -t else t
def rate (e:Endpoints E P)(t:P→R):Factor P E→R
 | .line k i j=>signed i (t (e.source k))-signed j (t (e.target k))
 | .matter v d c=>signed (xor d c) (t v)
def total (e:Endpoints E P)(t:P→R):List (Factor P E)→R
 | []=>0 | k::ks=>rate e t k+total e t ks
variable [DecidableEq P]
def point (p:P)(a:R)(v:P):R:=if v=p then a else 0
theorem single_site (e:Endpoints E P)(p:P)(a:R)(ks:List (Factor P E)):
 total e (point p a) ks=a*total e (point p (1:R)) ks:=by
 have step (k:Factor P E):rate e (point p a) k=a*rate e (point p 1) k:=by
  cases k with
  | line v i j=>
   cases i <;> cases j <;> dsimp [rate,signed,point] <;>
    by_cases s:e.source v=p <;> by_cases z:e.target v=p <;> simp [s,z] <;> grind
  | matter v d c=>cases d <;> cases c <;> dsimp [rate,signed,point] <;> by_cases h:v=p <;> simp [h] <;> grind
 induction ks with | nil=>dsimp [total];grind | cons k xs ih=>dsimp only [total];rw [step,ih];grind
#print axioms network
#print axioms single_site
end LQG.Kinematics.KS.OneRank.Charged
