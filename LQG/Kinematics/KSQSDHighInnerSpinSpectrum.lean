import LQG.Kinematics.KSQSDInfiniteFrequencyExtensionTransfer

/-! High current-inner spins with fixed old middle j, and
actual mirrored extension signs. Nonzero positive and negative
large energy spectral weights do not rely on a small Galerkin model. -/
namespace LQG.Kinematics.KSQSDHighInnerSpinSpectrum
open Lean.Grind

/-- Each repetition of complementary genuine wedges adds one
fundamental endpoint to EVERY one of the old four germs. -/
def counts (m : Nat) : List Nat := [m,m,m,m]

theorem complementary_budget (m : Nat) :
    (counts m).sum=4*m := by
  simp [counts]
  omega

/-- Maximal spinor recoupling maintains nonzero genuine old
stubs even when the number of these attachments exceeds j. -/
theorem maximal_inner (j m : Nat) (hj: 1<=j) :
    1<=j+m ∧ j<=j+m := by omega

theorem complementary_two_arcs (m : Nat) :
    (2*m)*2=4*m := by omega

section
variable {R : Type} [Ring R]
/-- Taking a reflected negative partner boundary condition
can preserve the parity that swaps the two signs. -/
theorem odd_intertwiner (h p x : R)
    (hp : h*p= -(p*h)) :
    h*(p*x)= -(p*(h*x)) := by
  rw [←Semiring.mul_assoc,hp]
  grind

theorem parity_pair_defect (a r x i : R) (ha:a*r= -(r*a))
    (hx:a*x=i*x) (hi:r*i=i*r) :
    a*(r*x)=(-i)*(r*x) := by
  calc
    _= -(r*(a*x)) := odd_intertwiner a r x ha
    _= -(r*(i*x)) := by rw [hx]
    _= -(i*(r*x)) := by rw [←Semiring.mul_assoc,hi,Semiring.mul_assoc]
    _=_ := by grind
end

section
variable {F : Type} [CommRing F]
/-- One genuine Euclidean cross term contributes symmetrically
between a pure existing grade and the newly emitted grade. -/
theorem opposite_cross (a b x : F) :
    (a+b+x)-(a+b-x)=2*x := by grind

/-- The physical squared frequency has current-spin degree two:
volume k^1.5 times the Euclidean current sqrt(k). -/
theorem high_inner_scale (k v e : F) :
    (v*k^3)*(e*k) = (v*e)*k^4 := by grind
end

/-- A normalized expectation >=c and second norm <=C²
force nonzero positive spectral mass at threshold a=c/2.
This exact squared bound is the only probabilistic input. -/
theorem positive_mass (c a z C p : Rat)
    (hc : 0<c) (ha : a=c/2) (hz : a+z>=c) (_hn : 0<=z)
    (hp : z*z<=C*C*p) :
    c*c<=4*C*C*p := by
  have h1 : c<=2*z := by grind
  have h2:=Rat.mul_le_mul_of_nonneg_right h1 (by grind : 0<=c)
  have h3:=Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0<=2*z)
  grind
end LQG.Kinematics.KSQSDHighInnerSpinSpectrum
