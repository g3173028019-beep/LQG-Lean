import LQG.Kinematics.KSPhysicalAreaCrossing
/-! Finite Hilbert-Schmidt mixed-eigenbasis estimate for absolute
values. Independent eigenframes are allowed: the off-diagonal matrix
element carries the genuine overlap, not equality of the basis labels.
This is the central scalar step of the noncommuting-area repair. -/
noncomputable section
namespace LQG.Kinematics.KS.AreaCross.HS
attribute [local instance] Classical.propDecidable
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def modulus (a:R):R:=if 0≤a then a else -a
private theorem square_nn (a:R):0≤a*a:=by
 by_cases pos:0≤a
 · exact OrderedRing.mul_nonneg pos pos
 · have p:0≤ -a:=by grind
   have h:=OrderedRing.mul_nonneg p p;grind
theorem scalar (a b:R):(modulus a-modulus b)*(modulus a-modulus b)≤(a-b)*(a-b):=by
 by_cases p:0≤a <;> by_cases q:0≤b
 · simp [modulus,p,q]
 · have h:=OrderedRing.mul_nonneg p (show 0≤ -b by grind)
   dsimp [modulus];rw [ite_eq_left p,ite_eq_right q];grind
 · have h:=OrderedRing.mul_nonneg (show 0≤ -a by grind) q
   dsimp [modulus];rw [ite_eq_right p,ite_eq_left q];grind
 · dsimp [modulus];rw [ite_eq_right p,ite_eq_right q];grind
/-- a,b are independently measured eigenvalues of two Hermitian
operators, and u+iv is the overlap of their eigenvectors. -/
structure MatrixEntry (R:Type) where
 a:R
 b:R
 u:R
 v:R
def contribution (f:R→R)(w:MatrixEntry R):R:=
 let z:=f w.a-f w.b
 (z*w.u)*(z*w.u)+(z*w.v)*(z*w.v)
theorem mixed_entry (w:MatrixEntry R):contribution modulus w≤contribution id w:=by
 have q:=scalar w.a w.b
 have h:=OrderedRing.mul_nonneg (show 0≤(w.a-w.b)*(w.a-w.b)-
    (modulus w.a-modulus w.b)*(modulus w.a-modulus w.b) by grind)
   (show 0≤w.u*w.u+w.v*w.v by have h1:=square_nn w.u;have h2:=square_nn w.v;grind)
 dsimp [contribution];grind
def sum (f:R→R):List (MatrixEntry R)→R | []=>0 | w::ws=>contribution f w+sum f ws
theorem mixed_bases (ws:List (MatrixEntry R)):sum modulus ws≤sum id ws:=by
 induction ws with
 | nil=>dsimp [sum];grind
 | cons w ws ih=>have h:=mixed_entry w;dsimp [sum];grind
/-- Account for both off-diagonal copies of a rectangular perturbation
in its Hermitian dilation; the other positive-root block contributes
a nonnegative norm square and need not have the same value. -/
theorem rectangular (ws:List (MatrixEntry R))(wanted other δ2:R)(aux:0≤other)
 (absolute:sum modulus ws=wanted+other)(dilation:sum id ws=2*δ2):wanted≤2*δ2:=by
 have z:=mixed_bases ws;grind
#print axioms mixed_bases
#print axioms rectangular
end LQG.Kinematics.KS.AreaCross.HS
