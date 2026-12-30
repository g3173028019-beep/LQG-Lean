import LQG.SpinFoam.MelonFaceHolonomy

/-! Exact adapted projective coordinates near a regular two-vertex face.
Fix the four genuine Lorentz frames X,Y,U,V. If their relative transport
has distinct eigenvalues on two linearly independent spinors z0,z1, use
z0+u*z1 at vertex one and T(U⁻¹)T(X)(z0+v*z1) at vertex two. The two
physical endpoint alignment determinants are then *exactly linear* in
the two complex chart coordinates, not merely linearized at a saddle.
The degenerate central/parabolic transport case is excluded here. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def spinAdd (u v : Spinor) : Spinor := (u.1+v.1,u.2+v.2)

def affineEigenChart (z0 z1 : Spinor) (u : ℂ) : Spinor :=
  spinAdd z0 (scale u z1)

lemma transport_spin_add (X : Frame) (z w : Spinor) :
    transport X (spinAdd z w)=spinAdd (transport X z) (transport X w) := by
  apply Prod.ext <;> simp [transport,spinAdd] <;> ring

lemma eigen_chart_nonzero {z0 z1 : Spinor} (h : areaDet z0 z1≠0) (u : ℂ) :
    affineEigenChart z0 z1 u ≠(0,0) := by
  intro E
  apply h
  have H : areaDet (affineEigenChart z0 z1 u) z1=areaDet z0 z1 := by
    unfold affineEigenChart areaDet spinAdd scale
    ring
  rw [E] at H
  simpa [areaDet] using H.symm

def matchedEigenChart (X U : Frame) (z0 z1 : Spinor) (v : ℂ) : Spinor :=
  transport U⁻¹ (transport X (affineEigenChart z0 z1 v))

lemma pulled_chart_front (X U : Frame) (z0 z1 : Spinor) (v : ℂ) :
    transport U (matchedEigenChart X U z0 z1 v)=transport X (affineEigenChart z0 z1 v) := by
  rw [matchedEigenChart,←transport_mul_frame,inv_mul_cancel,transport_id]

lemma pulled_chart_back (X Y U V : Frame) (z0 z1 : Spinor) (v : ℂ) :
    transport V (matchedEigenChart X U z0 z1 v)=
      transport Y (transport (X*U⁻¹*V*Y⁻¹) (affineEigenChart z0 z1 v)) := by
  rw [matchedEigenChart,←transport_mul_frame,←transport_mul_frame,←transport_mul_frame]
  have H : X*U⁻¹*V*Y⁻¹*Y=X*U⁻¹*V := by simp only [mul_assoc,inv_mul_cancel,mul_one]
  rw [H] <;> simp only [mul_assoc]

theorem front_determinant_coordinates (X U : Frame) (z0 z1 : Spinor) (u v : ℂ) :
    areaDet (transport U (matchedEigenChart X U z0 z1 v))
      (transport X (affineEigenChart z0 z1 u)) =
      areaDet z0 z1 * (u-v) := by
  rw [pulled_chart_front,transport_determinant]
  unfold affineEigenChart areaDet spinAdd scale
  ring

theorem back_determinant_coordinates (X Y U V : Frame) (z0 z1 : Spinor)
    (r0 r1 : ℂ)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r0 z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=scale r1 z1) (u v : ℂ) :
    areaDet (transport V (matchedEigenChart X U z0 z1 v))
      (transport Y (affineEigenChart z0 z1 u)) =
      areaDet z0 z1 * (r0*u-r1*v) := by
  rw [pulled_chart_back,transport_determinant]
  unfold affineEigenChart
  rw [transport_spin_add,transport_scale,h0,h1]
  unfold areaDet spinAdd scale
  ring

theorem eigenvalue_pair_reciprocal (X Y U V : Frame) (z0 z1 : Spinor)
    (r0 r1 : ℂ) (h : areaDet z0 z1≠0)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r0 z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=scale r1 z1) : r0*r1=1 := by
  have H := transport_determinant (X*U⁻¹*V*Y⁻¹) z0 z1
  rw [h0,h1] at H
  have E : areaDet (scale r0 z0) (scale r1 z1)=r0*r1*areaDet z0 z1 := by
    unfold areaDet scale
    ring
  rw [E] at H
  have H' : r0*r1*areaDet z0 z1=1*areaDet z0 z1 := by simpa only [one_mul] using H
  exact mul_right_cancel₀ h H'

/-- Explicit inverse, proving the full complex rank two of the physical
endpoint determinant map in this projective chart. -/
theorem eigen_chart_inverse (d r0 r1 u v : ℂ) (hd : d≠0) (hr : r0≠r1) :
    let f := d*(u-v)
    let g := d*(r0*u-r1*v)
    u=(g-r1*f)/(d*(r0-r1)) ∧ v=(g-r0*f)/(d*(r0-r1)) := by
  dsimp only
  have hr' := sub_ne_zero.mpr hr
  constructor <;> field_simp [hd,hr'] <;> ring

theorem regular_endpoint_isolated (X Y U V : Frame) (z0 z1 : Spinor)
    (r0 r1 : ℂ) (h : areaDet z0 z1≠0) (hr : r0≠r1)
    (h0 : transport (X*U⁻¹*V*Y⁻¹) z0=scale r0 z0)
    (h1 : transport (X*U⁻¹*V*Y⁻¹) z1=scale r1 z1) (u v : ℂ) :
    (areaDet (transport U (matchedEigenChart X U z0 z1 v))
      (transport X (affineEigenChart z0 z1 u))=0 ∧
      areaDet (transport V (matchedEigenChart X U z0 z1 v))
      (transport Y (affineEigenChart z0 z1 u))=0) ↔ u=0 ∧ v=0 := by
  rw [front_determinant_coordinates,back_determinant_coordinates X Y U V z0 z1 r0 r1 h0 h1]
  constructor
  · rintro ⟨F,G⟩
    obtain ⟨E1,E2⟩ := eigen_chart_inverse (areaDet z0 z1) r0 r1 u v h hr
    rw [F,G] at E1 E2
    exact ⟨by simpa using E1,by simpa using E2⟩
  · rintro ⟨rfl,rfl⟩
    simp

#print axioms front_determinant_coordinates
#print axioms back_determinant_coordinates
#print axioms eigenvalue_pair_reciprocal
#print axioms regular_endpoint_isolated
end
end LQG.SpinFoam.Melon
