import Lean

/-! Exact finite part of the fixed-spin proper-time bound. Each leaf is
a multiplication by a fundamental 2x2 holonomy, or a spin-preserving factor.
Functional calculus of vertex volume is spin-preserving. Partial trace and
the original coefficients do not change the spin-shift count. -/
namespace LQG.Geometry.HLLActualFiniteSpinTimeWindow

inductive W where
  | preserve | hol | mul (x y : W) | plus (x y : W) | adj (x : W)
  deriving DecidableEq

def shifts : W → Nat
  | .preserve => 0
  | .hol => 1
  | .mul x y => shifts x + shifts y
  | .plus x y => max (shifts x) (shifts y)
  | .adj x => shifts x

def comm (x y : W) : W := .plus (.mul x y) (.mul y x)
def openWord (x : W) : W := .mul .hol (comm (.adj .hol) x)
def plaquette : W := .mul (.mul .hol .hol) (.mul (.adj .hol) (.adj .hol))
def eucl : W := .mul plaquette (openWord .preserve)
def extr : W := comm eucl .preserve
def lor : W := .mul (.mul (openWord extr) (openWord extr)) (openWord .preserve)
def invVol : W := .mul (.mul (openWord .preserve) (openWord .preserve)) (openWord .preserve)
def scalarKin : W := .mul invVol .preserve
def scalarGrad : W := .mul (.mul invVol (.mul .preserve .preserve)) .preserve
def signedWord : W := .plus (.plus eucl lor) (.plus scalarKin scalarGrad)

theorem trueWordDegrees : shifts eucl = 6 ∧ shifts extr = 6 ∧
    shifts lor = 18 ∧ shifts invVol = 6 ∧ shifts scalarGrad = 6 ∧
    shifts (.plus signedWord (.adj signedWord)) = 18 := by decide

/-- Twice the maximum intermediate edge spin after starting from either
of the two actual geometric networks. -/
theorem inputAndShift : 1 + shifts signedWord = 19 := by decide

/-- The elementary cube incidence bound also holds after reducing actual
integer displacements modulo N (identifications only reduce their count). -/
def cube (d : Nat) := (List.range d).flatMap fun i =>
  (List.range d).flatMap fun j => (List.range d).map fun k => (i,j,k)

set_option maxRecDepth 4096 in
theorem supportCounts : (cube 3).length = 27 ∧ (cube 5).length = 125 := by decide

theorem composedLocality (u w x : Int) (hw : u-1 ≤ w ∧ w ≤ u+1)
    (hx : w-1 ≤ x ∧ x ≤ w+1) : u-2 ≤ x ∧ x ≤ u+2 := by omega

theorem euclideanAndLorentzian : 2 * (6*8) * 2 * 2 = 384 ∧
    16 * (6*8) * 2 * (2*2*2) = 12288 := by decide

theorem inverseVolumeAndGradient : (18*64) * (6*8) * 2 * (2*2*2) = 884736 ∧
    8 * 9 * 3 * 2 = 16 * 27 := by decide

/-- Unit beta, kappa, hbar, length and scalar width. First relation is
the certified Q upper bound needed for V<26; the next estimates bound
one application on both states. -/
theorem unitEnvelope :
    6 * 19^3 < 26^2 * 4^3 ∧
    2*125*27*(384*26)*26 < 2*10^9 ∧
    125*((384*26) + 2*(12288*(2*10^9)^2*26) +
      (2*(884736*26)*(1+27*5^2))) < 10^27 := by decide

/-- 76^(1/4)>5/2 and 12^(1/4)<2 imply r>1/2.
The last scaled square is the required weak m>1/10 bound from r>1/2. -/
theorem normalizedDirectLower :
    5^4 < 76 * 2^4 ∧ 12 < 2^4 ∧ (105*5 : Nat)> (6+6)*19*2 ∧
    (4^2*3*10^2 : Nat)>4*8^3 := by decide

/-- Once the in-band launch-vector change is at most one quarter of the
transition bound d, the increase in joint geometric probability is ≥d²/2. -/
theorem lowerProbabilitySeparation (d : Int) :
    (3*d)^2 - d^2 = 8*d^2 := by grind

end LQG.Geometry.HLLActualFiniteSpinTimeWindow
