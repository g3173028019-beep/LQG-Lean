import Std

/-! Quartic polynomials supplied by the exact directed-edge calculation
for arbitrary positive diagonal homogeneous co-triad. No simultaneous
zero of the three nearest-neighbor nested scalar brackets. -/
namespace LQG.Canonical.CubicDustAnisotropicFlatKernel

def N (a b c : Rat) : Rat :=
  7*a^2*b^2 + 7*a^2*c^2 +10*b^2*c^2
  -26*a^2*b*c -47*a*b^2*c -47*a*b*c^2

theorem sym (a b c : Rat) : N a b c=N a c b := by unfold N; grind

theorem difference (a b c : Rat) :
    N a b c-N b a c=3*c*(a-b)*(7*a*b-c*(a+b)) := by unfold N; grind

theorem equalTwo (a c : Rat) :
    N a a c-N c a a=3*a^2*(a-c)*(6*c-a) := by unfold N; grind

theorem diagonalN (a : Rat) : N a a a = -96*a^4 := by unfold N; grind

theorem specialRatio (c : Rat) : N (6*c) (6*c) c = -7776*c^4 := by unfold N; grind

private theorem posPow4 {a : Rat} (h : 0<a) : 0<a^4 := by
  have h2 : 0<a*a := Rat.mul_pos h h
  have h4 : 0<(a*a)*(a*a):=Rat.mul_pos h2 h2
  grind

/-- The physically distinct cases are a>b and a=b>c. Sorting the
three positive axis squares does not change the set of three tests. -/
theorem noAllZeroSorted (a b c : Rat) (hc : 0<c) (hcb : c≤b) (hba : b≤a) :
    ¬(N a b c=0 ∧ N b a c=0 ∧ N c a b=0) := by
  intro h
  have ha : 0<a := by grind
  have hb : 0<b := by grind
  have h1 : c*a≤b*a := Rat.mul_le_mul_of_nonneg_right hcb (Rat.le_of_lt ha)
  have h2 : c*b≤b*a := by
    have ht := Rat.mul_le_mul_of_nonneg_left (show c≤a by grind) (Rat.le_of_lt hb)
    grind
  have hab : 0<a*b := Rat.mul_pos ha hb
  have hgap : 0<7*a*b-c*(a+b) := by grind
  have hdiff := difference a b c
  have hd : 3*c*(a-b)*(7*a*b-c*(a+b))=0 := by grind
  have h3c : 0<3*c := by grind
  have heq : a=b := by
    by_cases hn : a=b
    · exact hn
    · have ht : 0<a-b := by grind
      have hpos := Rat.mul_pos (Rat.mul_pos h3c ht) hgap
      grind
  subst b
  by_cases e : a=c
  · subst c
    have hpow := posPow4 ha
    have hz := diagonalN a
    grind
  · have hagap : 0<a-c := by grind
    have ha2 := Rat.mul_pos ha ha
    have hcoef : 0<3*a^2*(a-c) := by
      have hh := Rat.mul_pos (Rat.mul_pos (show (0:Rat)<3 by decide) ha2) hagap
      grind
    have hz := equalTwo a c
    have hmul : (3*a^2*(a-c))*(6*c-a)=0 := by grind
    have hratio : a=6*c := by
      have hcases := Rat.mul_eq_zero.mp hmul
      grind
    have hspec := specialRatio c
    have hc4 := posPow4 hc
    grind

#print axioms noAllZeroSorted
#print axioms difference
#print axioms equalTwo
end LQG.Canonical.CubicDustAnisotropicFlatKernel
