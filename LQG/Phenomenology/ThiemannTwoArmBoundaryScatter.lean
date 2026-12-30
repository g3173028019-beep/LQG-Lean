import Std
/-! All-channel flux and the exchange boundary in the Bessel limit-circle
reference. Original finite-rank and trace-class scattering comparisons
are analytical. -/
namespace LQG.Phenomenology.ThiemannTwoArmBoundaryScatter
open Std Lean.Grind
structure Beam where
  ar : Rat
  ai : Rat
  br : Rat
  bi : Rat
def plusScaled (x : Beam) (q : Rat) (y : Beam) : Beam :=
  ⟨x.ar+q*y.ar, x.ai+q*y.ai, x.br+q*y.br, x.bi+q*y.bi⟩
def norm (x : Beam) : Rat := x.ar^2+x.ai^2+x.br^2+x.bi^2

theorem conserved_flux (q : Rat) (a b : Beam) (hq : 1-q^2≠0)
    (h : norm (plusScaled b q a)=norm (plusScaled a q b)) :
    norm b=norm a := by
  have z : (1-q^2)*(norm b-norm a)=0 := by
    dsimp [norm,plusScaled] at h ⊢
    grind
  rcases Rat.mul_eq_zero.mp z with h0|h0
  · contradiction
  · grind

/-- A swapping far boundary exchanges arms for every q=exp(−πk),
not only as k→∞. Complex components obey this scalar pair separately. -/
theorem swap_is_exact (a b x y q : Rat) (hq : 1-q^2≠0)
    (h1 : x+q*a=b+q*y) (h2 : y+q*b=a+q*x) : x=b ∧ y=a := by
  have hx : (1-q^2)*(x-b)=0 := by grind
  rcases Rat.mul_eq_zero.mp hx with h0|h0
  · contradiction
  · grind
/-- The two coherent combinations of the measured ports have
opposite phases at the same exchanging boundary. -/
theorem swap_eigenbeam (z a b : Rat) (nz : a≠0 ∨ b≠0)
    (h1 : b=z*a) (h2 : a=z*b) :
    (z=1 ∧ a=b) ∨ (z=(-1) ∧ a=(-b)) := by
  have ha : a≠0 := by
    intro ha
    have hb : b=0 := by rw [h1,ha];grind
    rcases nz with hx|hx <;> contradiction
  have h : ((z-1)*(z+1))*a=0 := by grind
  rcases Rat.mul_eq_zero.mp h with h0|h0
  · rcases Rat.mul_eq_zero.mp h0 with hz|hz
    · left;grind
    · right;grind
  · contradiction
end LQG.Phenomenology.ThiemannTwoArmBoundaryScatter
#print axioms LQG.Phenomenology.ThiemannTwoArmBoundaryScatter.conserved_flux
