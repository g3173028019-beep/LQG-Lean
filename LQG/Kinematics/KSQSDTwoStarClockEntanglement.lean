import Std.Tactic

/-! Two positive ordinary QSD history stars with one homogeneous scalar.
A nonzero mixed frequency curvature of the actual RMS root implements a
controlled phase on narrow *true spectral windows*, unlike a sum of clocks. -/
namespace LQG.Kinematics.KS.QSDTwoStarClockEntanglement
open Lean.Grind
section
variable {R : Type} [CommRing R]

/-- g is the actual mixed-sector frequency; 2a and 2b are the two
equal-frequency sectors. The conditional phase cannot be a pair of
independent one-cell phases as soon as a and b differ. -/
theorem mixed_clock_curvature (a b g : R) (h : g^2=2*(a^2+b^2)) :
    (2*g-2*a-2*b)*(g+a+b)=2*(a-b)^2 := by grind

/-- For a two by two amplitude table initially of rank one, a single
minus sign on the high/high cell gives a maximally correlated table
when all initial amplitudes coincide. -/
theorem controlled_phase_determinant (w : R) :
    w*(-w)-w*w= -2*w^2 := by grind

/-- Two columns (and two rows) have equal weight and zero cross
contraction. This holds independently of the size of the true
frequency separation; its square sets the waiting time instead. -/
theorem equal_schmidt_squares (w : R) :
    w*w+w*(-w)=0 ∧ w^2+(-w)^2=2*w^2 := by grind

/-- Norm-bound needed for the separated-mode witness on product
states. For local mean pairs (x,z), the separability bound is one,
NOT the operator norm two of the sum of the two correlations. -/
theorem product_bloch_identity (x z y w : R) :
    (x^2+z^2)*(y^2+w^2)-(x*w+z*y)^2=(x*y-z*w)^2 := by grind

/-- Residual one-site phases do not affect the genuinely two-site
conditional phase plaquette. -/
theorem diagonal_phase_plaquette (c a b u v t : R) :
    (c+a+u)+(c+b+v+t)-(c+a+v)-(c+b+u)=t := by grind
end

section
variable {A : Type} [Ring A]
def anti (a b : A) := a*b+b*a

/-- Disjoint true frequency subspaces: Z acts as + on the output
and - on the input of the off-diagonal area block. -/
theorem area_band_anticommutator (z f h : A)
    (hl : z*f=f) (hr : f*z= -f) (kl : z*h= -h) (kr : h*z=h) :
    anti z (f+h)=0 := by
  simp only [anti,Semiring.left_distrib,Semiring.right_distrib,hl,hr,kl,kr]
  grind

/-- The cross-energy part of the ordinary area measurement can be
read out by two phase settings only, no unbounded subtraction. -/
theorem phase_readout (diag off z : A)
    (hd : z*diag*z=diag) (ho : z*off*z= -off) :
    diag+off-z*(diag+off)*z=off+off := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    hd,ho]
  grind

/-- The cross terms in a rotated dichotomic setting vanish exactly,
not just in the two chosen preparation vectors. -/
theorem anticommuting_sum_square (x z : A) (h : x*z+z*x=0) :
    (x+z)*(x+z)=x*x+z*z := by
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  grind
end
end LQG.Kinematics.KS.QSDTwoStarClockEntanglement
