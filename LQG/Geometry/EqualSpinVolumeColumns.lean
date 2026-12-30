import LQG.Geometry.FourFaceFiniteTransform
/-! The full commutator column at every four-equal-spin recoupling level.
Multiplying the Legendre basis state by (2k+1) removes every denominator:
only two neighbors occur and both coefficients are manifest squares.
The measured oriented triple on the Gauss space is −i[M01,M02]/4. -/
namespace LQG.Geometry.EqualSpinVolumeColumns
open Lean.Grind LQG.Geometry.FourSpinorJets LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1800000
def eig (n:Nat) (k:Rat) := (n:Rat)*((n:Rat)+1)-k*(k+1)
def den (k:Rat) := 2*(2*k+1)
def K (n:Nat) (f:Nat→Rat) (r:Nat) := xApply n (yApply n f) r-yApply n (xApply n f) r
def rise (n k:Rat) := (k+1)^2*(n-k)^2
def fall (n k:Rat) := k^2*(n+k+1)^2

theorem xlead (n k:Nat) (hk:k≤n) (z:Boundary Rat) :
 pairAct z .ab (packet n (P k) (n+1))=eig n k*eval n (P k) z := by
 rw [x_transfer _ _ _ (off_chart _ _ (by omega))]
 unfold eval;rw [←sum_scale];apply sum_congr;intro r _
 rw [diagonal];unfold eig;grind

theorem ylead (n k:Nat) (z:Boundary Rat) :
 den k*pairAct z .ac (packet n (P k) (n+1))=
 up n k*eval n (P ((k:Rat)+1)) z+middle n k*eval n (P k) z+down n k*eval n (P ((k:Rat)-1)) z := by
 rw [y_transfer];unfold eval;rw [←sum_scale,←sum_scale,←sum_scale,←sum_scale,←sum_add,←sum_add]
 apply sum_congr;intro r _;unfold den
 calc _ = (2*(2*(k:Rat)+1)*yApply n (P k) r)*F n r z := by grind
      _ = _ := by rw [jacobi];grind

theorem xlinear (n:Nat) (f g h:Nat→Rat) (a b c:Rat) (r:Nat) :
 xApply n (fun s=>a*f s+b*g s+c*h s) r=
 a*xApply n f r+b*xApply n g r+c*xApply n h r := by unfold xApply;grind

theorem yscale (n:Nat) (f:Nat→Rat) (a:Rat) (r:Nat) :
 yApply n (fun s=>a*f s) r=a*yApply n f r := by cases r <;> simp only [yApply] <;> grind

theorem oriented_column (n:Nat) (k:Rat) (r:Nat) : (2*k+1)*K n (P k) r=
    rise n k*P (k+1) r-fall n k*P (k-1) r := by
 let m:=den k
 let u:=up (n:Rat) k;let c:=middle (n:Rat) k;let d:=down (n:Rat) k
 have e:(fun s=>m*yApply n (P k) s)=(fun s=>u*P (k+1) s+c*P k s+d*P (k-1) s):=
   funext (fun s=>jacobi n k s)
 have left:m*xApply n (yApply n (P k)) r=
       u*(eig n (k+1)*P (k+1) r)+c*(eig n k*P k r)+d*(eig n (k-1)*P (k-1) r) := by
   calc _ = xApply n (fun s=>m*yApply n (P k) s) r := by unfold xApply;grind
        _ = _ := by rw [e,xlinear,diagonal,diagonal,diagonal];rfl
 have xe:xApply n (P k)=(fun r=>eig n k*P k r):=funext (diagonal n k)
 have right:m*yApply n (xApply n (P k)) r=eig n k*(u*P (k+1) r+c*P k r+d*P (k-1) r) := by
   rw [xe,yscale];have h:=congrFun e r;grind
 unfold K rise fall;dsimp [m,den,u,c,d,up,middle,down,eig] at left right
 grind

theorem irreducible (n k:Nat) :
  (k<n→0<rise n k) ∧ (0<k→0<fall n k) ∧ rise n n=0 ∧ fall n 0=0 := by
 have hk0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have hn0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 constructor
 · intro hk
   have h:n=k+(n-(k+1))+1:=by omega
   have e:=congrArg (fun a:Nat=>(a:Rat)) h
   simp only [Semiring.natCast_add] at e
   have hy:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n-(k+1))
   have a:0<(k:Rat)+1:=by grind
   have b:0<(n:Rat)-k:=by grind
   have s:=OrderedRing.mul_pos (OrderedRing.mul_pos a a) (OrderedRing.mul_pos b b)
   unfold rise;grind
 · constructor
   · intro hk
     have h:k=(k-1)+1:=by omega
     have e:=congrArg (fun a:Nat=>(a:Rat)) h
     simp only [Semiring.natCast_add] at e
     have hy:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k-1)
     have a:0<(k:Rat):=by grind
     have b:0<(n:Rat)+k+1:=by grind
     have s:=OrderedRing.mul_pos (OrderedRing.mul_pos a a) (OrderedRing.mul_pos b b)
     unfold fall;grind
   · simp [rise,fall];grind
#print axioms oriented_column
#print axioms xlead
#print axioms ylead
end LQG.Geometry.EqualSpinVolumeColumns
