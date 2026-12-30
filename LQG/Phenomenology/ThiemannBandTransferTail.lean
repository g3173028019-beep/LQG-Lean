import Std
/-! Uniform tail certificate for the original horizontal [1,2] →
vertical positive/negative scalar readout. At negative level a=2j
the measured raw weight satisfies π² p_j=4 atan²(a/(a²+2))/j.
All bounds below are valid for arbitrarily many unsummed real levels,
not just up to the cutoff of the rational certificate. -/
namespace LQG.Phenomenology.TRBandTransferTail
open Std Lean.Grind
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Since atan(x)≤x≤1/(2j) in the actual positive interval, the
angle-squared Born numerator bounds the jth true ultraviolet leak. -/
theorem level_envelope (j angle mass:R)(jpos:0<j)(apos:0≤angle)
    (atan_bound:2*j*angle≤1)(measured:j*mass=4*angle*angle):
    j*j*j*mass≤1:=by
  have v:=OrderedRing.mul_nonneg (le_of_lt jpos) apos
  have p:0≤2*j*angle:=by grind
  have sq:=OrderedRing.mul_le_mul_of_nonneg_right atan_bound p
  calc j*j*j*mass=(j*j)*(j*mass):=by grind
       _=(2*j*angle)*(2*j*angle):=by rw [measured];grind
       _≤1:=by grind

def rem (x:R):R:=1/(2*x*x)

/-- A true telescoping majorant at the actual density-two levels.
No use of a floating approximation of zeta(3). -/
theorem one_step (x mass:R)(hx:0<x)
    (level:(x+1)*(x+1)*(x+1)*mass≤1):
    mass+rem (x+1)≤rem x:=by
  have h1:(0:R)<1:=OrderedRing.zero_lt_one
  have y:0<x+1:=by grind
  have x2:=OrderedRing.mul_pos hx hx
  have y2:=OrderedRing.mul_pos y y
  have yp:=OrderedRing.mul_pos y2 y
  have X:2*x*x≠0:=by grind
  have Y:2*(x+1)*(x+1)≠0:=by grind
  have A:=Field.div_mul_cancel (x:=(1:R)) X
  have ratioY:=Field.div_mul_cancel (x:=(1:R)) Y
  let B:=2*x*x*((x+1)*(x+1)*(x+1))
  have two:0<2*x*x:=by grind
  have bp:0<B:=OrderedRing.mul_pos two yp
  have A':rem x*B=(x+1)*(x+1)*(x+1):=by
    unfold rem B
    calc 1/(2*x*x)*(2*x*x*((x+1)*(x+1)*(x+1)))=
         (1/(2*x*x)*(2*x*x))*((x+1)*(x+1)*(x+1)):=by grind
         _=_:=by rw [A];grind
  have B':rem (x+1)*B=x*x*(x+1):=by
    unfold rem B
    calc 1/(2*(x+1)*(x+1))*(2*x*x*((x+1)*(x+1)*(x+1)))=
        (1/(2*(x+1)*(x+1))*(2*(x+1)*(x+1)))*(x*x*(x+1)):=by grind
         _=_:=by rw [ratioY];grind
  have cmp:=OrderedRing.mul_le_mul_of_nonneg_right level (le_of_lt two)
  have cap:mass*B≤2*x*x:=by dsimp [B];grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right bp).mp
  have left:(mass+rem (x+1))*B=mass*B+rem (x+1)*B:=by grind
  rw [left,A',B']
  grind

def remainingSum (mass:R→R) (x:R):Nat→R
  | 0=>0
  | n+1=>mass (x+1)+remainingSum mass (x+1) n

/-- Majorize every remainingSum sum beyond cutoff x, uniformly in the
number of retained (and distinct!) negative gravitational levels. -/
theorem all_remaining (mass:R→R)
    (point:∀j:R,0<j→j*j*j*mass j≤1)(x:R)(hx:0<x)(n:Nat):
    remainingSum mass x n≤rem x:=by
  induction n generalizing x with
  | zero =>
    unfold remainingSum rem
    have x2:=OrderedRing.mul_pos hx hx
    have nzero:2*x*x≠0:=by grind
    have A:=Field.div_mul_cancel (x:=(1:R)) nzero
    have h1:(0:R)<1:=OrderedRing.zero_lt_one
    by_cases ok:0≤(1:R)/(2*x*x)
    · exact ok
    · have neg:(1:R)/(2*x*x)≤0:=by grind
      have den:0≤2*x*x:=by grind
      have no:=OrderedRing.mul_le_mul_of_nonneg_right neg den
      grind
  | succ n ih=>
    have one:(0:R)<1:=OrderedRing.zero_lt_one
    have y:0<x+1:=by grind
    have split:=one_step x (mass (x+1)) hx (point (x+1) y)
    have prev:=ih (x+1) y
    rw [remainingSum]
    grind
end LQG.Phenomenology.TRBandTransferTail
#print axioms LQG.Phenomenology.TRBandTransferTail.level_envelope
#print axioms LQG.Phenomenology.TRBandTransferTail.all_remaining
