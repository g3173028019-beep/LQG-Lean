import LQG.Kinematics.AxisGroup
import LQG.Phenomenology.ThiemannIsotropic

/-! # Actual fundamental SU(2) Wilson rectangles in the diagonal Bianchi chart
This bridges the kinematics lane's unitary one-parameter subgroups and the
phenomenology lane's effective Hamiltonian. On a spatially homogeneous diagonal
connection a full finite loop, not only its infinitesimal commutator, gives
sin b_i sin b_j in the complementary generator projection. This derives the
Euclidean pair factor only; the separately regularized Lorentzian factor is not
silently obtained from the same Wilson loop. Source: 2603.18175v3 Eqs. (10–12).
-/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix
noncomputable section

def nx : Direction := ⟨1,0,0,by norm_num⟩
def ny : Direction := ⟨0,1,0,by norm_num⟩
def nz : Direction := ⟨0,0,1,by norm_num⟩

def face (a b : Direction) (s t : ℝ) : SU2 :=
  curve a s * curve b t * curve a (-s) * curve b (-t)

theorem face_is_commutator (a b : Direction) (s t : ℝ) :
    face a b s t = curve a s * curve b t * (curve a s)⁻¹ * (curve b t)⁻¹ := by
  simp [face,curve_neg]

def projection (n : Direction) (U : SU2) : ℝ :=
  -2*(generator n * U.val).trace.re

private theorem halfAngle (s : ℝ) : Real.sin s=2*Real.sin (s/2)*Real.cos (s/2) := by
  convert Real.sin_two_mul (s/2) using 2; ring

local macro "project_loop" : tactic =>
  `(tactic| simp only [projection,face,Submonoid.coe_mul,generator,curve,nx,ny,nz,
      pairMat,spinA,spinB,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.cons_val,Matrix.of_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im,neg_div,Real.sin_neg,Real.cos_neg])


theorem xy_projection (s t : ℝ) : projection nz (face nx ny s t)=Real.sin s*Real.sin t := by
  rw [halfAngle s, halfAngle t]
  project_loop
  ring

theorem yz_projection (s t : ℝ) : projection nx (face ny nz s t)=Real.sin s*Real.sin t := by
  rw [halfAngle s, halfAngle t]
  project_loop
  ring

theorem zx_projection (s t : ℝ) : projection ny (face nz nx s t)=Real.sin s*Real.sin t := by
  rw [halfAngle s, halfAngle t]
  project_loop
  ring

/-- The cyclic Euclidean piece is extracted from three genuine group elements. -/
def euclidFaces (x y z : ℝ) : ℝ :=
  projection nz (face nx ny x y) + projection nx (face ny nz y z) + projection ny (face nz nx z x)

theorem integrated_axes_origin (x y z : ℝ) : euclidFaces x y z =
    Real.sin x*Real.sin y+Real.sin y*Real.sin z+Real.sin z*Real.sin x := by
  simp [euclidFaces,xy_projection,yz_projection,zx_projection]

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann

/-- Restore the separately stipulated mLQC-I Lorentz factors from the cited
scheme, but replace every shared sine *pair* by its SU(2) Wilson rectangle. -/
theorem bianchi_F_from_faces (M : Model) (x y z : ℝ) :
    F M x y z =
    projection nz (face nx ny x y)*(1-lorentz M*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)) +
    projection nx (face ny nz y z)*(1-lorentz M*(Real.cos y+Real.cos x)*(Real.cos z+Real.cos x)) +
    projection ny (face nz nx z x)*(1-lorentz M*(Real.cos z+Real.cos y)*(Real.cos x+Real.cos y)) := by
  simp [F,pairTerm,xy_projection,yz_projection,zx_projection]

#print axioms xy_projection
#print axioms bianchi_F_from_faces
end
end LQG.Canonical.Plaquette
