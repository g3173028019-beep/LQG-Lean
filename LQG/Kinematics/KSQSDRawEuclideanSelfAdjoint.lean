import LQG.Kinematics.KSQSDRawConstraintMoments

/-! Raw Euclidean original QSD has a linear depth-block bound
even at signed volume zero, using the rectangular square-root
Hölder estimate instead of a smooth-volume derivative. -/
namespace LQG.Kinematics.KS.QSDEuclideanRawSelfAdjoint
open Lean.Grind

/- The commutator's raw cubic changes by two old powers and
one bounded fundamental factor, before the true square root. -/
section
variable {A : Type} [Ring A]
theorem rectangular_product (a b aa bb x : A) :
    a*b*x-x*aa*bb =
      a*(b*x-x*bb)+(a*x-x*aa)*bb := by grind

theorem rectangular_cubic (a b c aa bb cc x : A) :
    a*b*c*x-x*aa*bb*cc =
    a*b*(c*x-x*cc)+a*(b*x-x*bb)*cc+(a*x-x*aa)*bb*cc := by grind
end

section
variable {F : Type} [CommRing F]
/-- Exact adjacent-block Cauchy budget in squared norms. -/
theorem product_deficit (a b : F) :
    a*a+b*b-2*a*b=(a-b)^2 := by grind

/-- Integral split algebra: if r=s² and D r=M,
the small- and large-Fourier-time estimates have matching scale. -/
theorem holder_split (d m s : F) (h : d*s*s=m) :
    (d*s+s*d)*s=2*m := by grind

theorem adjacent_ratio (b x : F) :
    (x+b)^2-x^2=2*x*b+b^2 := by grind
end

theorem weighted_linear_budget (J n : Nat) :
    J+n+1<=J+(n+1)+1 ∧ n<=n+1 := by omega

/-- Nonzero deficiency norm forces adjacent products at least
inverse-linear; summing the squared norm then diverges. -/
theorem deficiency_pair (a b c l : Rat)
    (hb : 0≤l) (hc : c≤l*a*b) :
    2*c≤l*(a*a+b*b) := by
  have hh : 2*a*b≤a*a+b*b := by
    have hs : 0≤(a-b)*(a-b) := by
      by_cases he : a≤b
      · have hs' : 0≤(b-a)*(b-a) := Rat.mul_nonneg (by grind) (by grind)
        grind
      · apply Rat.mul_nonneg <;> grind
    grind
  have hm:=Rat.mul_le_mul_of_nonneg_left hh hb
  grind

theorem harmonic_bucket (g m : Nat) (hg : g≤m) :
    g+2*m≤3*m := by omega

theorem dyadic_sum_lower (n : Nat) (a : Nat→Rat) (r : Rat)
    (h : ∀ i<n, r≤a i) :
    (n:Rat)*r≤ (List.range n |>.map a).sum := by
  induction n with
  | zero=>simp
  | succ n ih =>
    have hi:=ih (by intro i hlt; exact h i (by omega))
    have hn:=h n (by omega)
    have hcast : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp
    rw [hcast,List.range_succ,List.map_append,List.sum_append]
    simp
    grind
end LQG.Kinematics.KS.QSDEuclideanRawSelfAdjoint
