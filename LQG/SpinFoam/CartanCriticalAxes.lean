import LQG.SpinFoam.CriticalSingularPair
import LQG.SpinFoam.NonstationaryWedge

/-! Sharp classification of the two exceptional axes at every nonzero
Lorentz boost. If an endpoint modulus reaches one, both unit coherent
polarizations are forced onto the same pole and the genuine relative
matrix has the required adjoint singular pair. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set Filter LightlikePort Laplace Edge
open scoped ComplexConjugate
noncomputable section

theorem polar_bounds {a:Spinor}(ha:sizeSq a=1):‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1:=by
  simp only [sizeSq,normSq_eq_norm_sq] at ha
  constructor <;> nlinarith [sq_nonneg ‖a.1‖,sq_nonneg ‖a.2‖,norm_nonneg a.1,norm_nonneg a.2]

theorem north_forced {a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(p:‖a.1‖*‖b.1‖=1):
    a.2=0 ∧ b.2=0:=by
  have a1:‖a.1‖=1:=le_antisymm (polar_bounds ha).1 (p ▸ mul_le_of_le_one_right (norm_nonneg _) (polar_bounds hb).1)
  have b1:‖b.1‖=1:=le_antisymm (polar_bounds hb).1 (p ▸ mul_le_of_le_one_left (norm_nonneg _) (polar_bounds ha).1)
  simp only [sizeSq,normSq_eq_norm_sq,a1,b1,one_pow] at ha hb
  exact ⟨norm_eq_zero.mp (by nlinarith [norm_nonneg a.2]),norm_eq_zero.mp (by nlinarith [norm_nonneg b.2])⟩

theorem south_forced {a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(p:‖a.2‖*‖b.2‖=1):
    a.1=0 ∧ b.1=0:=by
  have ax:sizeSq (antipode a)=1:=(sizeSq_antipode _).trans ha
  have bx:sizeSq (antipode b)=1:=(sizeSq_antipode _).trans hb
  have hp:‖(antipode a).1‖*‖(antipode b).1‖=1:=by simpa [antipode] using p
  simpa [antipode] using north_forced ax bx hp

theorem true_north {a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(p:‖a.1‖*‖b.1‖=1)(r:ℝ):
    singularFor (cartanFrame r) a b:=by
  obtain ⟨aa,bb⟩:=north_forced ha hb p
  apply singular_from_alignment _ ha hb <;> simp [areaDet,act,transport,cartanFrame,aa,bb]

theorem true_south {a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(p:‖a.2‖*‖b.2‖=1)(r:ℝ):
    singularFor (cartanFrame r) a b:=by
  obtain ⟨aa,bb⟩:=south_forced ha hb p
  apply singular_from_alignment _ ha hb <;> simp [areaDet,act,transport,cartanFrame,aa,bb]

theorem weight_moduli (r:ℝ)(a b:Spinor):
    ‖weightA r a*weightC r b‖=‖a.1‖*‖b.1‖ ∧ ‖weightB r a*weightD r b‖=‖a.2‖*‖b.2‖:=by
  have x(s:ℝ):Real.exp (-s)*Real.exp s=1:=by rw [←Real.exp_add];simp
  constructor
  · unfold weightA weightC;rw [mul_mul_mul_comm,←ofReal_mul,x];simp
  · unfold weightB weightD;rw [mul_mul_mul_comm,←ofReal_mul,mul_comm (Real.exp (r/2)),x];simp

theorem axis_tests (r:ℝ){a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(No:¬singularFor (cartanFrame (2*r)) a b):
    ‖weightA r a*weightC r b‖ < 1 ∧ ‖weightB r a*weightD r b‖ < 1:=by
  rw [(weight_moduli r a b).1,(weight_moduli r a b).2]
  have A:‖a.1‖*‖b.1‖ ≤ 1:=(mul_le_of_le_one_right (norm_nonneg _) (polar_bounds hb).1).trans (polar_bounds ha).1
  have B:‖a.2‖*‖b.2‖ ≤ 1:=(mul_le_of_le_one_right (norm_nonneg _) (polar_bounds hb).2).trans (polar_bounds ha).2
  exact ⟨lt_of_le_of_ne A (fun h=>No (true_north ha hb h _)),lt_of_le_of_ne B (fun h=>No (true_south ha hb h _))⟩

#print axioms true_north
#print axioms axis_tests
end
end LQG.SpinFoam.Magnetic
