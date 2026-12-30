import LQG.Continuum.ClockThermodynamicPressureTrap
/-! Scale-by-two reconstruction of the absolute excess free energy.
Only a pair of neighboring physical volumes is needed for each
increment. An independently measured next pair gives an a posteriori
bound on the unmeasured tail; no extrapolation by fitting powers. -/
namespace LQG.Continuum.ClockPressureReadout
open Std Lean.Grind
variable {R:Type}[CommRing R]
/-- 16^n times the positive partial quadrature up to the n-th
reference size. Keeping the numerator avoids assumptions about
rational division in the finite identity. -/
def dyadicSum (S:Nat→R):Nat→R|0=>0|n+1=>16*dyadicSum S n+S n
theorem log_telescope (G S:Nat→R)(balance:∀j,S j=16*G j-G (j+1))(n:Nat):
 (16:R)^n*G 0=dyadicSum S n+G n:=by
 induction n with
 | zero=>simp only [Semiring.pow_zero,dyadicSum];grind
 | succ n ih=>rw [Semiring.pow_succ,dyadicSum,balance]
              have a:=congrArg (fun x:R=>16*x) ih;grind
def weighted (S:Nat→R)(j n:Nat):R:=
 if j<n then (16:R)^(n-(j+1))*S j else 0
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem nonnegative_pow (x:R)(h:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
theorem largest_increment (S:Nat→R)(pos:∀j,0≤S j)(j n:Nat):weighted S j n≤dyadicSum S n:=by
 have one:0<(1:R):=OrderedRing.zero_lt_one
 have c:0≤(16:R):=by grind
 have D(i):0≤dyadicSum S i:=by
   induction i with
   | zero=>simp only [dyadicSum];grind
   | succ k h=>have H:=OrderedRing.mul_nonneg c h;have P:=pos k;rw [dyadicSum];grind
 induction n with
 | zero=>simp only [weighted,Nat.not_lt_zero,↓reduceIte,dyadicSum];grind
 | succ n ih=>
   by_cases e:j<n
   · have z:n+1-(j+1)=n-(j+1)+1:=by omega
     simp only [weighted,e,↓reduceIte] at ih
     have mf:=OrderedRing.mul_le_mul_of_nonneg_left ih c;have plus:=pos n
     simp only [weighted,show j<n+1 by omega,↓reduceIte,z,Semiring.pow_succ,dyadicSum];grind
   · by_cases t:j=n
     · subst j;have prev:=OrderedRing.mul_nonneg c (D n)
       simp only [weighted,Nat.lt_add_one,↓reduceIte,Nat.sub_self,Semiring.pow_zero,dyadicSum];grind
     · simp only [weighted,show ¬j<n+1 by omega,↓reduceIte];exact D (n+1)
/-- The measured next two-box log S_n brackets the TAIL, not its
first omitted term under a decay ansatz. -/
theorem measured_tail (G S:Nat→R)(balance:∀j,S j=16*G j-G (j+1))
 (trap:∀j,G j≤S j ∧ S j≤16*G j)(n:Nat):
 let E:=(16:R)^n*G 0-dyadicSum S n
 E=G n ∧ E≤S n ∧ S n≤16*E:=by
 have h:=log_telescope G S balance n;have k:=trap n;dsimp only;grind
/-- Sharp surface order in the physical dilation itself. Here q is
z−1, G0 is the anchor, Gz is the actual thermodynamic correction
of the z-fold cube, not the bare shape or a positive replacement. -/
theorem surface_order {q G0 Gz M:R}(qp:0≤q)(g0:0≤G0)
 (split:Gz=(q+1)^4*G0-M)(bounds:q^4*G0≤M ∧ M≤(q+1)^4*G0):
 0≤Gz ∧ Gz≤((q+1)^4-q^4)*G0 ∧ Gz≤4*(q+1)^3*G0:=by
 have D:=four_volume_width qp g0 bounds.1 bounds.2;dsimp only at D;grind
end ordered
#print axioms log_telescope
#print axioms measured_tail
#print axioms surface_order
end LQG.Continuum.ClockPressureReadout
