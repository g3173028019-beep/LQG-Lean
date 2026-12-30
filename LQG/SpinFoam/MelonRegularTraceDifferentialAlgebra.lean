import LQG.SpinFoam.MelonTraceCoordinateInversion
import LQG.SpinFoam.MelonWeylNormAlgebra

/-! Exact algebraic nondegeneracy behind the local phase-resonant trace
curve. In logarithmic eigenvalue coordinates (ell,theta), the trace
differential is multiplication by r-r⁻¹ applied to d ell+i d theta.
The physical phase is d theta+gamma d ell. A one-dimensional kernel
remains in each regular complex trace plane; no critical-angle
degeneracy is hidden in gamma. This is the real/complex linear
algebra of the derivative, not a measure-theoretic implicit theorem. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind Std

variable {K : Type} [Field K]

theorem trace_regular_differential_nonzero (r : K) (hr : r≠0)
    (h : r^2≠1) : r-r⁻¹≠0 := by
  intro E
  apply h
  grind

theorem trace_regular_derivative_nonzero (r : K) (hr:r≠0)
    (h:r^2≠1) : 1-(r⁻¹)^2≠0 := by
  intro E
  apply h
  grind

/- Multiplication by the imaginary-resonance tangent 1-i gamma
never kills a nonzero trace differential when real gamma and
i²=-1 are interpreted over an ordered real base. -/
namespace WeylNorm
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

def phaseTangent (γ : R) : C R := (1,-γ)

theorem phase_tangent_norm (γ : R) :
    magnitudeSq (phaseTangent γ)=1+γ^2 := by
  simp only [phaseTangent,magnitudeSq];grind

theorem phase_tangent_nonzero (γ : R) :
    phaseTangent γ≠(0,0) := by
  intro H
  have E:=congrArg Prod.fst H
  exact Field.zero_ne_one E.symm

theorem regular_curve_tangent_nonzero (γ : R) (q : C R) (hq : q≠(0,0)) :
    cmul q (phaseTangent γ)≠(0,0) := by
  intro E
  have H:=congrArg magnitudeSq E
  rw [magnitude_mul,phase_tangent_norm] at H
  have Q : magnitudeSq q≠0 := fun H=>hq ((magnitude_zero_iff q).mp H)
  have S:=OrderedRing.sq_nonneg (a:=γ)
  have O:=OrderedRing.zero_lt_one (R:=R)
  have z : magnitudeSq ((0,0):C R)=0 := by simp only [magnitudeSq];grind
  rw [z] at H
  rcases Field.of_mul_eq_zero H with H|H
  · exact Q H
  · grind

/-- In complex logarithmic coordinates the real resonance phase
differential is exactly the independent linear row gamma*dell+dtheta.
The second row Dell is chosen as the coordinate along the curve;
the coordinate transition is an exact inverse and ignores no gamma
values. -/
def resonanceCoordinates (γ : R) (u : C R) : C R :=
  (u.1,γ*u.1+u.2)

def inverseResonanceCoordinates (γ : R) (v : C R) : C R :=
  (v.1,v.2-γ*v.1)

theorem resonance_coordinates_left_inverse (γ : R) (u : C R) :
    inverseResonanceCoordinates γ (resonanceCoordinates γ u)=u := by
  apply Prod.ext <;> simp only [resonanceCoordinates,inverseResonanceCoordinates] <;> grind

theorem resonance_coordinates_right_inverse (γ : R) (v : C R) :
    resonanceCoordinates γ (inverseResonanceCoordinates γ v)=v := by
  apply Prod.ext <;> simp only [resonanceCoordinates,inverseResonanceCoordinates] <;> grind

theorem resonance_differential_kernel (γ : R) (u : C R) :
    γ*u.1+u.2=0 ↔
      ∃a:R,u=(a,-γ*a) := by
  constructor
  · intro H
    exact ⟨u.1,Prod.ext rfl (by grind)⟩
  · rintro ⟨a,rfl⟩;grind

def complexMultiplyInverse (q z : C R) : C R :=
  let a:=cmul (cconj q) z
  (a.1/magnitudeSq q,a.2/magnitudeSq q)

theorem complex_multiply_left_inverse (q z : C R) (hq : q≠(0,0)) :
    complexMultiplyInverse q (cmul q z)=z := by
  have N : magnitudeSq q≠0 := fun h=>hq ((magnitude_zero_iff q).mp h)
  unfold magnitudeSq at N
  apply Prod.ext <;> simp only [complexMultiplyInverse,cmul,cconj,magnitudeSq] <;> grind

theorem complex_multiply_right_inverse (q z : C R) (hq : q≠(0,0)) :
    cmul q (complexMultiplyInverse q z)=z := by
  have N : magnitudeSq q≠0 := fun h=>hq ((magnitude_zero_iff q).mp h)
  unfold magnitudeSq at N
  apply Prod.ext <;> simp only [complexMultiplyInverse,cmul,cconj,magnitudeSq] <;> grind

theorem regular_trace_phase_differential_kernel (γ : R) (q z : C R) (hq : q≠(0,0)) :
    (resonanceCoordinates γ (complexMultiplyInverse q z)).2=0 ↔
      ∃a:R,z=cmul q (a,-γ*a) := by
  constructor
  · intro H
    have E := (resonance_differential_kernel γ (complexMultiplyInverse q z)).mp H
    obtain ⟨a,A⟩:=E
    refine ⟨a,?_⟩
    have J:=complex_multiply_right_inverse q z hq
    rw [A] at J
    exact J.symm
  · rintro ⟨a,rfl⟩
    rw [complex_multiply_left_inverse q (a,-γ*a) hq]
    simp only [resonanceCoordinates]
    grind

#print axioms regular_curve_tangent_nonzero
#print axioms resonance_differential_kernel
#print axioms complex_multiply_left_inverse
#print axioms regular_trace_phase_differential_kernel
end WeylNorm
#print axioms trace_regular_differential_nonzero
end LQG.SpinFoam.ClosedTransport
