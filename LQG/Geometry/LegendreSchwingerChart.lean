import LQG.Geometry.EqualSpinShapeTransfer
/-! Diagonalize the physical 01 pair contraction at every equal spin.
The coefficient recursion constructs the shifted Legendre recoupling
basis, rather than postulating angular momentum recoupling data.
Endpoint-safe contiguous identities will give an irreducible shape Jacobi
matrix directly from the monomial Schwinger transfer. -/
namespace LQG.Geometry.LegendreSchwingerChart
open Lean.Grind Std
set_option maxHeartbeats 1600000
def P (k:Rat) : Nat→Rat
 | 0=>1
 | r+1=> -(k-(r:Rat))*(k+(r:Rat)+1)*P k r/(((r:Rat)+1)^2)
def d (r:Nat) : Rat := ((r:Rat)+1)^2

theorem denom_pos (r:Nat) : 0<d r := by
 have hn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=r)
 have hz:0<(r:Rat)+1 := by grind
 have hh:=OrderedRing.mul_pos hz hz;unfold d;grind

theorem cancel (a b d:Rat) (ne:d≠0) (h:d*a=d*b) : a=b := by
 have e:=Field.mul_inv_cancel ne
 calc a = d⁻¹*(d*a) := by grind
      _ = d⁻¹*(d*b) := by rw [h]
      _ = b := by grind

theorem step (k:Rat) (r:Nat) : d r*P k (r+1)= -(k-(r:Rat))*(k+(r:Rat)+1)*P k r := by
 have nz : d r≠0 := by have h:=denom_pos r;grind
 have e:=Field.mul_inv_cancel nz
 change d r*((-(k-(r:Rat))*(k+(r:Rat)+1)*P k r)/d r)=_
 rw [Field.div_eq_mul_inv];grind

/-- No denominator k−r is used; includes truncation and highest-degree
edges for the neighboring representations. -/
theorem contiguous (k:Rat) (r:Nat) :
    (k+1-(r:Rat))*P (k+1) r=(k+1+(r:Rat))*P k r := by
 induction r with
 | zero=>simp [P];grind
 | succ r ih=>
   have nz:d r≠0:=by have h:=denom_pos r;grind
   apply cancel _ _ (d r) nz
   simp only [Semiring.natCast_succ]
   have s0:=step k r;have s1:=step (k+1) r
   calc _ = (k-(r:Rat))*(d r*P (k+1) (r+1)) := by grind
        _ = -((k-(r:Rat))*(k+(r:Rat)+2))*((k+1-(r:Rat))*P (k+1) r) := by rw [s1];grind
        _ = (k+1+((r:Rat)+1))*(d r*P k (r+1)) := by rw [ih,s0];grind
        _ = _ := by grind

theorem up_step (k:Rat) (r:Nat) : d r*P (k+1) (r+1)= -(k+(r:Rat)+1)*(k+(r:Rat)+2)*P k r := by
 rw [step]
 calc _ = -(k+(r:Rat)+2)*((k+1-(r:Rat))*P (k+1) r) := by grind
      _ = _ := by rw [contiguous];grind
theorem down_step (k:Rat) (r:Nat) : d r*P (k-1) (r+1)= -(k-(r:Rat))*(k-(r:Rat)-1)*P k r := by
 have z:=contiguous (k-1) r
 have e:(k-(r:Rat))*P k r=(k+(r:Rat))*P (k-1) r := by
   rw [show k-1+1=k by grind] at z;exact z
 rw [step]
 calc _ = -(k-(r:Rat)-1)*((k+(r:Rat))*P (k-1) r) := by grind
      _ = _ := by rw [←e];grind

theorem off_chart (k r:Nat) (h:k<r) : P (k:Rat) r=0 := by
 induction r with
 | zero=>omega
 | succ r ih=>
   have nz:d r≠0:=by have hd:=denom_pos r;grind
   apply cancel _ _ (d r) nz
   rw [step];by_cases hk:k=r
   · subst k;grind
   · rw [ih (by omega)];grind

theorem leading_nonzero (k:Nat) : P (k:Rat) k≠0 := by
 induction k with
 | zero=>change (1:Rat)≠0;decide
 | succ k ih=>
   have z:=up_step (k:Rat) k
   simp only [Semiring.natCast_succ]
   intro e;rw [e] at z
   have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
   have h1:0<(k:Rat)+k+1:=by grind
   have h2:0<(k:Rat)+k+2:=by grind
   have hn:=OrderedRing.mul_pos h1 h2
   have nz:((k:Rat)+k+1)*((k:Rat)+k+2)≠0:=by grind
   apply ih;apply cancel _ _ _ nz;grind

def xApply (n:Nat) (v:Nat→Rat) (r:Nat) :=
 ((n:Rat)-r)*((n:Rat)+r+1)*v r+d r*v (r+1)
def yApply (n:Nat) (v:Nat→Rat) : Nat→Rat
 | 0=>0
 | r+1=>((r:Rat)+1)*(2*(n:Rat)-(r:Rat))*v (r+1)+((n:Rat)-r)^2*v r

theorem diagonal (n:Nat) (k:Rat) (r:Nat) :
    xApply n (P k) r=((n:Rat)*((n:Rat)+1)-k*(k+1))*P k r := by
 unfold xApply;rw [step];grind

def up (n k:Rat) := -(k+1)*(n-k)^2
def middle (n k:Rat) := (2*k+1)*(k^2+k+n^2)
def down (n k:Rat) := -k*(n+k+1)^2

theorem jacobi (n:Nat) (k:Rat) (r:Nat) :
    (2*(2*k+1))*yApply n (P k) r=
    up n k*P (k+1) r+middle n k*P k r+down n k*P (k-1) r := by
 cases r with
 | zero=>simp [yApply,P,up,middle,down];grind
 | succ r=>
   have nz:d r≠0 := by have h:=denom_pos r;grind
   apply cancel _ _ (d r) nz
   change d r*(2*(2*k+1)*(((r:Rat)+1)*(2*(n:Rat)-(r:Rat))*P k (r+1)+((n:Rat)-r)^2*P k r))=_
   calc _ = 2*(2*k+1)*(((r:Rat)+1)*(2*(n:Rat)-(r:Rat))*(d r*P k (r+1))+
             ((n:Rat)-r)^2*d r*P k r) := by grind
        _ = up n k*(d r*P (k+1) (r+1))+middle n k*(d r*P k (r+1))+down n k*(d r*P (k-1) (r+1)) := by
          rw [step,up_step,down_step];unfold up middle down d;grind
        _ = _ := by grind
#print axioms diagonal
#print axioms jacobi
end LQG.Geometry.LegendreSchwingerChart
