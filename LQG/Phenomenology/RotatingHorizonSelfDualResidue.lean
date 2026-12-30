import Std

/-! # Actual small residue that reverses sign with nonzero integral J
For n equal spins the continued Verlinde contour at z=iπ reduces to a
finite Taylor coefficient in t=(z−iπ)/i. This leaf derives the fourth
numerator derivative at ALL n from the genuine product rule and combines
it with the sinc and angular momentum jets for n=7,J=10. Rational
intervals suffice: the exact hyperbolic cotangents need no decimal
matrix diagonalization. The residue identity and continuous IVT limit
are proved analytically in horizon-selfdual-residue-zeros.md. -/
namespace LQG.Phenomenology.SelfDualResidue
open Lean.Grind Std

structure Moments (R : Type) where
  m₁ : R
  m₂ : R
  m₃ : R
  m₄ : R

section Ring
variable {R:Type} [Field R]

/-- Derivatives of a normalized power of `cosh t+C sinh t`. Adjoining
one puncture multiplies by this actual entire function, which has
successive derivatives C,1,C,1 at zero. -/
def more (C:R) (m : Moments R) : Moments R :=
  ⟨m.m₁+C,m.m₂+2*C*m.m₁+1,m.m₃+3*C*m.m₂+3*m.m₁+C,
    m.m₄+4*C*m.m₃+6*m.m₂+4*C*m.m₁+1⟩

def moments (C:R) : Nat → Moments R
  | 0 => ⟨0,0,0,0⟩
  | n+1 => more C (moments C n)

def formula (n C:R) : Moments R :=
  ⟨n*C, n+n*(n-1)*C^2,
   (3*n^2-2*n)*C+n*(n-1)*(n-2)*C^3,
   3*n^2-2*n+n*(n-1)*(6*n-8)*C^2+n*(n-1)*(n-2)*(n-3)*C^4⟩

theorem successor (n C:R) : more C (formula n C)=formula (n+1) C := by
  unfold more formula; congr 1 <;> grind

def scalarCount : Nat → R
  | 0 => 0
  | n+1 => scalarCount n+1

theorem exact_moments (C:R) (n:Nat) : moments C n=formula (scalarCount n) C := by
  induction n with
  | zero => unfold moments formula scalarCount; congr 1 <;> grind
  | succ n ih => rw [moments,ih,successor]; rfl

/-- `u_2,u_4` are the coefficients in the inverse sixth power of sinc;
its denominator has coefficients -1 and 7/15. The three remaining
factors are the sine character, the inverse sinc and the actual
puncture product, not independently chosen approximate saddles. -/
def jet (s d u₂ u₄ : R) (m : Moments R) : R :=
  ((u₄-u₂*d^2/6+d^4/120)*d)+
     (u₂-d^2/6)*d*m.m₂*s^2/2+d*m.m₄*s^4/24

def Q (s y d:R) : R :=
  (665+7140*y+4200*y^2)*s^4+(70+420*y)*(6-d^2)*s^2+64-20*d^2+d^4

/- Work over an ordered field below, so integer factorials and rational
Taylor denominators cannot silently vanish in positive characteristic. -/
end Ring

section Ordered
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem exact_seven (s C d u₂ u₄:R) (u2 : u₂-1=0) (u4 : 15*u₄-15*u₂+7=0) :
    120*jet s d u₂ u₄ (moments C 7)= d*Q s (C^2) d := by
  rw [exact_moments]; unfold jet formula Q; simp only [scalarCount]
  grind

/-- These very weak exact intervals imply that the true n=7,J=10
residue has opposite signs at s=15/4 and 6. Both endpoint colours
have 1<coth²(πs)<1.03. -/
theorem lower_colour (y:R) (lo:1≤y) (hi:100*y≤103) (hi2:100*y^2≤107) :
    Q (15/4:R) y 21 < 0 := by unfold Q; grind

theorem upper_colour (y:R) (lo:1≤y) (lo2:1≤y^2) (hi:100*y≤103) :
    0 < Q (6:R) y 21 := by unfold Q; grind
end Ordered
end LQG.Phenomenology.SelfDualResidue
#print axioms LQG.Phenomenology.SelfDualResidue.exact_moments
#print axioms LQG.Phenomenology.SelfDualResidue.exact_seven
#print axioms LQG.Phenomenology.SelfDualResidue.lower_colour
#print axioms LQG.Phenomenology.SelfDualResidue.upper_colour
