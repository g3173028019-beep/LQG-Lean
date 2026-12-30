import Std
/-! Exact all-resolution sign certificates for the constrained LRS Kasner
initial torus, not a floating fit. At t=1 fix q=(1,1,1), expanding
velocities v=w=2/3, and m=n² (n equal cells in each spatial direction).
The magnitude p/q of the contracting velocity is solved, not prescribed.
For the physical contribution
 F(a,v)=(4m/r) atan(av/(4mr)), r²=1−(a²+v²)/(4m),
 the bounds x−x³/3 ≤ atan x ≤ x for x≥0 yield
 8pq(3mD−p²)/D² ≤ F(p/q,2/3) ≤ 24mpq/D,
 D=(36m−4)q²−9p². The following strict, cleared inequalities include
 EVERY integer m≥1, thus also every actual square refinement. -/
namespace LQG.Continuum.KasnerInitial
open Lean.Grind Std
def disc {R:Type}[CommRing R](m p q:R):R:=(36*m-4)*q^2-9*p^2
def lp {R:Type}[CommRing R](m:R):R:=12*m+1
def lq {R:Type}[CommRing R](m:R):R:=36*m
def up {R:Type}[CommRing R](m:R):R:=48*m^2+4*m+1
def uq {R:Type}[CommRing R](m:R):R:=144*m^2
def lowSign {R:Type}[CommRing R](m:R):R:=
 let p:=lp m;let q:=lq m
 4*(27*m*(9*m-2)-1)*disc m p q-1296*m*p*q*(9*m-2)^2
def highSign {R:Type}[CommRing R](m:R):R:=
 let p:=up m;let q:=uq m;let d:=disc m p q
 16*p*q*(3*m*d-p^2)*(9*m-2)-4*m*d^2
def eval (k:Int):List Nat→Int
 | []=>0
 | a::w=>(a:Int)+k*eval k w
private theorem coeff_nonneg (k:Int)(hk:0≤k)(cs:List Nat):0≤eval k cs:=by
 induction cs with
 | nil=>simp only [eval];omega
 | cons a w ih=>simp only [eval];have H:=Int.mul_nonneg hk ih;omega
private theorem coeff_pos (k:Int)(hk:0≤k)(a:Nat)(ha:0<a)(cs:List Nat):
 0<eval k (a::cs):=by
 simp only [eval];have H:=Int.mul_nonneg hk (coeff_nonneg k hk cs);omega
private theorem leftP (k:Int):lowSign (k+1)=eval k
 [323280,1086912,1206900,443232]:=by
 simp only [lowSign,disc,lp,lq,eval];grind
private theorem rightP (k:Int):highSign (k+1)=eval k
 [4790949372,50345332668,231504950592,613248124032,1033573701888,
  1151305150464,848671727616,399608266752,109151649792,13186105344]:=by
 simp only [highSign,disc,up,uq,eval];grind
private theorem lowD (k:Int):disc (k+1) (lp (k+1)) (lq (k+1))=
 eval k [39951,126792,133488,46656]:=by simp only [disc,lp,lq,eval];grind
private theorem upD (k:Int):disc (k+1) (up (k+1)) (uq (k+1))=
 eval k [638271,3305304,6831504,7046784,3628800,746496]:=by
 simp only [disc,up,uq,eval];grind
theorem cutoff_signs (m:Int)(unit:1≤m):
 0<lowSign m ∧ 0<highSign m ∧
 0<disc m (lp m) (lq m) ∧ 0<disc m (up m) (uq m):=by
 let k:=m-1
 have K:0≤k:=by dsimp [k];omega
 have E:m=k+1:=by dsimp [k];omega
 rw [E,leftP,rightP,lowD,upD]
 exact ⟨coeff_pos k K _ (by decide) _,coeff_pos k K _ (by decide) _,
  coeff_pos k K _ (by decide) _,coeff_pos k K _ (by decide) _⟩
/-- Two strict signs have direct meaning, without an assumption that
the cutoff correction is friendly or that numerical extraction finds
the right physical branch. The upper endpoint is lower endpoint plus
1/(144m²); both sides of the O(n^-4) remainder are controlled. -/
theorem numerators (m:Int):
 3*lp m-lq m=3 ∧ up m=4*m*lp m+1 ∧ uq m=4*m*lq m:=by
 simp only [lp,lq,up,uq];grind
#print axioms cutoff_signs
#print axioms numerators
end LQG.Continuum.KasnerInitial
