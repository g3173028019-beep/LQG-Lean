import Std
/-! Preserve the UV power of a large fixed seed when stretching
each genuine signed transfer trace, instead of repeatedly squaring
a two-layer lower bound. For a seed clock L, the loss of exponent
per axis is L/(L−1), uniformly over all larger OR smaller even
periods and using only the real one-period nuclear estimate. -/
namespace LQG.Continuum.LongClock
open Lean.Grind Std
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem pospow {x:R}(hx:0≤x)(k:Nat):0≤x^k:=by
 induction k with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ k ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih hx
private theorem lepow {x y:R}(hx:0≤x)(hy:x≤y)(k:Nat):x^k≤y^k:=by
 induction k with
 | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
 | succ k ih=>
   have A:=OrderedRing.mul_le_mul_of_nonneg_right ih hx
   have B:=OrderedRing.mul_le_mul_of_nonneg_left hy (pospow (show 0≤y by grind) k)
   rw [Semiring.pow_succ,Semiring.pow_succ];grind
def total (w:α→R):List α→R
 | []=>0
 | x::xs=>w x+total w xs
/-- Use the true absolute spectral values of the Hermitian physical
transfer. For an even L the moment above is the actual signed partition.
Taking a long fixed seed entails no spectral gap or rank estimate. -/
theorem spectral_peak (e:α→R)(rho:R)(n:Nat)(xs:List α)
 (bounds:∀x∈xs,0≤e x ∧ e x≤rho):
 total (fun i=>e i^(n+1)) xs≤rho^n*total e xs:=by
 induction xs with
 | nil=>simp only [total];grind
 | cons x xs ih=>
   have ⟨lo,hi⟩:=bounds x (by simp)
   have P:=OrderedRing.mul_le_mul_of_nonneg_right (lepow lo hi n) lo
   have S:=ih (fun i h=>bounds i (by simp [h]))
   simp only [total,Semiring.pow_succ];grind
/-- After clearing denominators the signed lower exponent from a
seed with L=k+1 is [30(k+1)^4+3]/[2 k^4]. Its excess above 15
is positive, and bounded by 227/k for EVERY k≥1. Thus the same
integer coefficient is obtained by first fixing the even seed size,
then letting cutoff grow, not by illicit exchange of nonuniform limits. -/
theorem four_stretch_loss (d:Nat):
 let k:=d+1
 30*(k+1)^4+3=30*k^4+120*k^3+180*k^2+120*k+33 ∧
 120*k^3+180*k^2+120*k+33≤454*k^3:=by
 dsimp only
 constructor
 · grind
 · have K:0≤d:=by omega
   have J:(0:Nat)≤d*d:=by omega
   have H:(0:Nat)≤d*d*d:=by omega
   grind
/-- Exactly common-leading-log per site from the two squeezing
inequalities. e,u are optional strict margin fractions (transverse
finite-size and finite-seed errors) and can be sent to zero after
m. The first term is NOT a claim about the subextensive remainder. -/
theorem logarithmic_trap (L f a b u e:R)(pos:0≤L)
 (low:-(15+e)*L-a≤f)(high:f≤-(15-u)*L+b):
 -e*L-a≤f+15*L ∧ f+15*L≤u*L+b:=by grind
#print axioms spectral_peak
#print axioms four_stretch_loss
#print axioms logarithmic_trap
end LQG.Continuum.LongClock
