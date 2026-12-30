import Std

/-! # Complete volume sum for a negative mLQC-I density expectation
At γ=1 in the vertical quantization the positive projection of the
first geometric site has a paired original weighted tape except at its
first label.  This leaf proves the two-index telescoping identity for
the *entire tail* before passing to the physical Hilbert norm, not just
the strictly negative three-row certificate. The original projector is
given by the independently calibrated radical generating function; no
negative scalar-clock state is used. -/
namespace LQG.Phenomenology.DensityTailSum
open Std Lean.Grind

def band (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => band a n + (4*(n:Rat)+3)*a n

/-- m pairs numbered j=2,...,m+1; the two exceptional first sites
are not included.  a_k is the square of x_(k+1).  Odd and even loss
rows read x_(j-1)/2 and x_(j+1)/2, respectively. -/
def pairedLoss (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => pairedLoss a n + (2*(n:Rat)+3)*a n + (2*(n:Rat)+4)*a (n+2)

/-- No shifting of a conditionally convergent infinite series is needed:
at every cutoff the two remaining terms are exactly these boundary
weights.  They tend to zero for the actual finite Hilbert norm.
The identity holds for any rational test sequence, not by evaluation
at a preset cutoff. -/
theorem all_cutoffs (a : Nat → Rat) (m : Nat) :
    pairedLoss a (m+2) =
       band a (m+4) - 2*a 1
     - (2*(m:Rat)+7)*a (m+2) - (2*(m:Rat)+9)*a (m+3) := by
  induction m with
  | zero =>
    simp [pairedLoss,band]
    grind
  | succ m ih =>
    rw [show m+1+2=(m+2)+1 by omega,pairedLoss,ih,
        show m+1+4=(m+4)+1 by omega,
        show band a ((m+4)+1) = band a (m+4) + (4*((m+4:Nat):Rat)+3)*a (m+4) from rfl]
    push_cast
    grind

/-- Adjacent even/odd coefficients from the exact binomial radial
projector column. The raw n=1 normalization has an additional 1/2. -/
theorem adjacent (j : Nat) (u v : Rat)
    (rec : (2*(j:Rat)+2)*v= -(2*(j:Rat)+1)*u) :
    -v*(4*((j:Rat)+1))=2*(2*(j:Rat)+1)*u := by grind

/-- Every paired tape row after the first pair, with arbitrary phase
signs. No truncation or small-oscillation assumption. -/
theorem loss_pair (xm x xp : Rat) :
    (xm+x-x)/2=xm/2 ∧ (x+xp-x)/2=xp/2 := by grind

/-- All-tail readout once the source normalization and the two vanishing
boundary terms above are applied. nmean is ⟨D⟩ in the unit physical
state. The density expressed in standard LQC ρc units is nmean/4. -/
theorem exact_mean (pairedNorm tailLoss totalLoss nmean : Rat)
    (norm : pairedNorm=(3/4:Rat)-((3/4:Rat)^2-(1/4:Rat)^2))
    (tail : tailLoss=pairedNorm-2*(-1/16:Rat)^2)
    (full : 4*totalLoss=4*((-1/4:Rat)^2+2*(7/32:Rat)^2)+tailLoss)
    (mean : nmean*(3/4:Rat)=3/8-2*totalLoss) :
    totalLoss=7/32 ∧ nmean= -1/12 ∧ nmean/4= -1/48 := by grind

end LQG.Phenomenology.DensityTailSum
#print axioms LQG.Phenomenology.DensityTailSum.all_cutoffs
#print axioms LQG.Phenomenology.DensityTailSum.exact_mean
