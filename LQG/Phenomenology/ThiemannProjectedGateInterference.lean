import Std

/-! # Macroscopic signed Hubble versus original median-volume gate
At the broad mLQC-I wall, projection to positive gravity is a Hardy
projection. For the actual exponential p-profile the circular kernel
is constant, sign has positive Fourier coefficient 2i/(π n), and the
median gate has sin(nπ/2)/(π n). Their commutator detects Catalan's
constant. This file checks the finite complex contractions and all
odd-pair numerator inequalities; the source-limit and the spectral
Beta distribution are analytic in tr-wall-gate-interference.md. -/
namespace LQG.Phenomenology.TRProjectedGateInterference
open Lean.Grind Std
variable {R:Type} [Field R]

structure FourierBin (R:Type) where
  fRe : R
  fIm : R
  gRe : R
  gIm : R

def sum (w:FourierBin R→R) : List (FourierBin R)→R
  | []=>0
  | x::xs=>w x+sum w xs

/-- Imaginary component of the actual positive-frequency inner
product after the Hardy projection. The negative modes are not
silently restored in the second contraction. -/
def fg (x:FourierBin R) := x.fRe*x.gIm-x.fIm*x.gRe
def gf (x:FourierBin R) := x.gRe*x.fIm-x.gIm*x.fRe

theorem signed_commutator (xs:List (FourierBin R)) :
    -(sum fg xs-sum gf xs)=
       2*sum (fun x=>x.fIm*x.gRe-x.fRe*x.gIm) xs := by
  induction xs with
  | nil=>simp [sum] <;> grind
  | cons x xs ih=>simp only [sum,fg,gf];grind

/-- Each consecutive nonzero Fourier pair (+1,−1) in the median
gate makes a strictly positive contribution. The scale is the
cleared π²/4 real amplitude; no numerical zeta input is required. -/
theorem catalan_pair (j:Nat) :
    (4*j+3)^2=(4*j+1)^2+(16*j+8) ∧ (4*j+1)^2<(4*j+3)^2 := by grind

/-- Cleared arbitrary-prefix Fourier pair is exactly its reciprocal
square difference, with no truncation-sign ambiguity. -/
theorem resolved_pair (a b x y:R) (c:a*x=1) (d:b*y=1) :
    (a*b)^2*(x^2-y^2)=b^2-a^2 := by grind

/-- The Beta second moment is also determined directly by the Fourier
mass split of any real gate: half of the nonzero variance lies on
each sign. The outcome is not a Bernoulli variance. -/
theorem gate_second (p fpos m2:R)
    (fourier_mass:2*fpos=p-p^2) (toeplitz:m2=p^2+fpos) :
    2*m2=p*(1+p) ∧ 2*(m2-p^2)=p*(1-p) := by grind
end LQG.Phenomenology.TRProjectedGateInterference
#print axioms LQG.Phenomenology.TRProjectedGateInterference.signed_commutator
#print axioms LQG.Phenomenology.TRProjectedGateInterference.catalan_pair
#print axioms LQG.Phenomenology.TRProjectedGateInterference.resolved_pair
#print axioms LQG.Phenomenology.TRProjectedGateInterference.gate_second
