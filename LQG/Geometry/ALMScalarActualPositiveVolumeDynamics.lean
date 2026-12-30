import Lean

/-! Strict positivity of the original alpha=3 intrinsic spin-two pair
sum, and finite-source perturbation algebra for nonzero mixing on
the strict positive massless-scalar time branch. -/
namespace LQG.Geometry.ALMScalarActualPositiveVolumeDynamics
open Lean.Grind

def D (r : Rat) : Rat := r*(r+1)/2-6
def crossSq (r : Rat) : Rat := 36-D r^2-D r

theorem spinTwoFiveChannels :
    (D 0,D 1,D 2,D 3,D 4)=(-6,-5,-3,0,4) ∧
    (crossSq 0,crossSq 1,crossSq 2,crossSq 3,crossSq 4)=(6,16,30,36,16) := by
  simp only [D,crossSq]
  grind

/-- Conservative exact trigonometric bounds (in units of pi) imply a
strictly positive shifted Lorentz pair even for the highest channel. -/
theorem shiftedPair (r ell : Rat)
    (h : (r=0 ∧ 4/3≤ell) ∨ (r=1 ∧ 4/3≤ell) ∨
         (r=2 ∧ 1≤ell) ∨ (r=3 ∧ 1≤ell) ∨ (r=4 ∧ -1/3≤ell)) :
    1/3≤ell+D r/6 := by
  rcases h with h | h | h | h | h <;> rcases h with ⟨h,hell⟩ <;> subst r <;> grind [D]

/-- On the genuine four-ray Gauss space the ordered cross-ray D
sum is minus the sum of the four total Casimirs. The actual vector
identity applies componentwise. -/
theorem gaussCrossSum (a b c d : Rat) (h : a+b+c+d=0) :
    2*(a*b+a*c+a*d+b*c+b*d+c*d)=-(a^2+b^2+c^2+d^2) := by
  have hh : (a+b+c+d)^2=0 := by rw [h];grind
  grind

/-- Sum the shifted pair estimate without assigning independent
classical values to noncommuting pair scalar operators. -/
theorem sumShift (xs : List (Rat × Rat))
    (h : ∀ x ∈ xs, 1/3≤x.1+x.2/6) :
    (xs.length : Rat)/3≤(xs.map Prod.fst).sum+(xs.map Prod.snd).sum/6 := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 1/3≤y.1+y.2/6 := by
      intro y hy
      exact h y (by simp [hy])
    have hh := ih ht
    simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    grind

theorem strictIntrinsic (n tr d : Rat)
    (hn : 0<n) (hd : d≤0) (h : n/3≤tr+d/6) :
    0<tr := by grind

/-- Positive-frequency cutoff f=x on the two finite limiting
spectral supports has identity divided-difference derivative. -/
theorem identityDifference (x y fx fy g : Rat)
    (hx : fx=x) (hy : fy=y) (hne : x≠y)
    (h : (x-y)*g=fx-fy) : g=1 := by
  have h1 : (x-y)*(g-1)=0 := by grind
  grind

/-- Smooth plateau cutoff equal to one has zero off-diagonal
divided-difference derivative on the identified finite supports. -/
theorem plateauDifference (x y fx fy g : Rat)
    (hx : fx=1) (hy : fy=1) (hne : x≠y)
    (h : (x-y)*g=fx-fy) : g=0 := by grind

/-- A genuine nonzero finite source matrix element remains nonzero
after the explicit quadratic remainder of the positive cutoff. -/
theorem nonzeroLinear (lambda a C e : Rat)
    (hl : 0<lambda) (ha : 0<a)
    (hC : 0≤C) (h : lambda*C<a)
    (he : -C*lambda^2≤e ∧ e≤C*lambda^2) :
    0<lambda*a+e := by
  have hp := OrderedRing.mul_pos hl (show 0<a-lambda*C by grind)
  grind

end LQG.Geometry.ALMScalarActualPositiveVolumeDynamics
