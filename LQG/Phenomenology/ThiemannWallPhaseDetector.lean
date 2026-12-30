import Std

/-! # A common detector of the mLQC-I boundary phase
Two actual normalized branches on the bare unweighted cosine-angle
detector add coherently. Their squared modulus has a measurable first
harmonic which is absent from the slow volume or Hubble law. Full
physical two-scale convergence is proved analytically in
tr-wall-holonomy-fringes.md; the algebra and actual detector discrimination
for any finite partition are checked here. -/
namespace LQG.Phenomenology.TRWallPhase
open Lean.Grind
section Harmonics
variable {R : Type} [Field R]

/-- Real/imaginary complex amplitudes of the two channels; c,s belong
to their common fast phase, not to the independent free data a,b,d,e.
In particular retaining just the two diagonal probabilities is wrong. -/
theorem actual_intensity (a b d e c s : R) (trig : c*c+s*s=1) :
  let re := (a+d)*c+(e-b)*s
  let im := (b+e)*c+(a-d)*s
  re*re+im*im = a*a+b*b+d*d+e*e
    +2*(a*d+b*e)*(c*c-s*s)-4*(b*d-a*e)*c*s := by
  dsimp; grind

/-- Sampling the entire measured harmonic at 2t=0,π/2,π,3π/2 fixes
both quadratures and its mean without a β-dependent reference. -/
theorem four_angle_readout (p q v : R) :
  let a:=p+2*q
  let b:=p-2*v
  let c:=p-2*q
  let d:=p+2*v
  a+b+c+d=4*p ∧ a-c=4*q ∧ b-d= -4*v := by
  dsimp; constructor
  · grind
  · constructor <;> grind
end Harmonics

structure Bin where
  first : Rat
  second : Rat

def chosen (rule : Nat → Bool) (j : Nat) : List Bin → Rat
  | [] => 0
  | a::as => (if rule j then a.first else a.second)+chosen rule (j+1) as
def best : List Bin → Rat
  | [] => 0
  | a::as => (if a.first≤a.second then a.second else a.first)+best as
def total : List Bin → Rat
  | [] => 0
  | a::as => a.first+a.second+total as
def variation : List Bin → Rat
  | [] => 0
  | a::as => (if a.first≤a.second then a.second-a.first else a.first-a.second)+variation as

/-- Equal prior factor 1/2 is applied *after* choosing a hypothesis.
No angular-only decision rule can outperform the per-angle larger
likelihood. Works with zero bins too. -/
theorem angular_optimal (rule : Nat → Bool) (j : Nat) (bins : List Bin) :
    chosen rule j bins ≤ best bins := by
  induction bins generalizing j with
  | nil => simp [chosen,best]
  | cons a as ih =>
    have h:=ih (j+1)
    simp only [chosen,best]
    split <;> split <;> grind

/-- The two binwise alternatives might have equal total masses. Their
optimal normalized success is then 1/2 plus one quarter of the L¹
difference of the two laws, not the pure-state Helstrom advantage. -/
theorem success_formula (bins : List Bin) :
    2*best bins=total bins+variation bins := by
  induction bins with
  | nil => simp [best,total,variation] <;> grind
  | cons a as ih =>
    simp only [best,total,variation]
    split <;> grind

end LQG.Phenomenology.TRWallPhase
#print axioms LQG.Phenomenology.TRWallPhase.actual_intensity
#print axioms LQG.Phenomenology.TRWallPhase.angular_optimal
#print axioms LQG.Phenomenology.TRWallPhase.success_formula
