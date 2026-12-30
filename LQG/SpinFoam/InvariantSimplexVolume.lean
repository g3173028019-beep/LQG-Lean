import LQG.SpinFoam.NormalVolumeClosure
import LQG.SpinFoam.QuantizedReggeVertex
import Mathlib.Analysis.SpecialFunctions.Arcosh
/-! The rank test uses just the Lorentz inner products of the four original
timelike normals. Removing the first timelike direction is exactly the
Schur complement of its (-1) Gram entry. The resulting 3×3 determinant
is the square of the ordinary signed three-volume of rest-frame spatial
normals. The dihedral phase is their signed inverse hyperbolic cosine. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian Benchmark Finset Filter
open scoped Topology
noncomputable section
variable (P:NormalGeometry)
def restNormal(i:Fin 4):Four:=normalAt ((P.spinFrame 0)⁻¹*P.spinFrame i.succ)
def cos0(i:Fin 4):ℝ:= -mink (P.normal 0) (P.normal i.succ)
lemma time_rest(i:Fin 4):(restNormal P i).1=cos0 P i:=by
  have h:=gauge_cosh (P.spinFrame 0)⁻¹ (P.spinFrame 0) (P.spinFrame i.succ)
  rw [inv_mul_cancel,cosh_is_time,cosh_is_gram,spin_normal,spin_normal] at h;exact h
lemma rest_inner(i j:Fin 4):mink (restNormal P i) (restNormal P j)=mink (P.normal i.succ) (P.normal j.succ):=by
  have h:=gauge_cosh (P.spinFrame 0)⁻¹ (P.spinFrame i.succ) (P.spinFrame j.succ)
  rw [cosh_is_gram,cosh_is_gram,spin_normal,spin_normal] at h;exact neg_injective h
lemma rest_eu(i j:Fin 4):eu (side P i) (side P j)=mink (P.normal i.succ) (P.normal j.succ)+cos0 P i*cos0 P j:=by
  calc _=mink (restNormal P i) (restNormal P j)+(restNormal P i).1*(restNormal P j).1:=by
         change eu (restNormal P i).2 (restNormal P j).2= -_*_+eu (restNormal P i).2 (restNormal P j).2+_*_;ring
       _= _:=by rw [rest_inner,time_rest,time_rest]
/-- Lorentz-invariant Gram determinant after removing the anchored time axis. -/
def projectedGram(P:NormalGeometry):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>mink (P.normal i.castSucc.succ) (P.normal j.castSucc.succ)+cos0 P i.castSucc*cos0 P j.castSucc
def spatialGram3(u v w:Spatial):Matrix (Fin 3) (Fin 3) ℝ:=!![eu u u,eu u v,eu u w;eu v u,eu v v,eu v w;eu w u,eu w v,eu w w]
lemma eu_gram_squared(u v w:Spatial):(spatialGram3 u v w).det=signedVolume u v w ^2:=by
  rw [Matrix.det_fin_three];simp [spatialGram3,eu,signedVolume];ring
attribute [local irreducible] eu restVec cos0 signedVolume
lemma invariant_volume_sq:(projectedGram P).det=(restVolume P)^2:=by
  have q(i j:Fin 3):projectedGram P i j=eu (side P i.castSucc) (side P j.castSucc):=(rest_eu P _ _).symm
  have mat:projectedGram P=spatialGram3 (side P 0) (side P 1) (side P 2):=by
    ext i j;rw [q];fin_cases i <;>fin_cases j <;>rfl
  rw [mat];exact eu_gram_squared (side P 0) (side P 1) (side P 2)
lemma angle_arcosh(e:Face):normalAngle P e=if 0<P.orientation e then Real.arcosh (P.cosine e) else -Real.arcosh (P.cosine e):=by
  obtain ⟨c,s⟩:=angle_cosh_sinh (P:=P) e;rw [←c];unfold NormalGeometry.sine at s
  split_ifs at s ⊢ with o
  · have a:0<normalAngle P e:=Real.sinh_pos_iff.mp (s ▸ P.magn_pos e)
    exact (Real.arcosh_cosh a.le).symm
  · have a:normalAngle P e<0:=Real.sinh_neg_iff.mp (s ▸ neg_neg_of_pos (P.magn_pos e))
    rw [←Real.cosh_neg (normalAngle P e),Real.arcosh_cosh (neg_nonneg.mpr a.le),neg_neg]
/-- Any nondegenerate, admissible quantized normal geometry has the canonical
unwindowed Lorentzian two-phase vertex asymptotic. -/
theorem invariant_simplex(γ:ℝ)(cross:ℕ)(h:NodeParity P)(vol:(projectedGram P).det≠0):
    ∃R:NormalGeometry.GeometricDatum P,∃A B:ℂ,A≠0 ∧ B≠0 ∧
      Tendsto (fun m:ℕ=>(m:ℂ)^12*canonicalAmplitude R.D γ m cross-
        16*(A*exp (↑((m:ℝ)*γ*normalAction P)*I)+B*exp (-↑((m:ℝ)*γ*normalAction P)*I))) atTop (𝓝 0):=by
  rw [invariant_volume_sq] at vol
  exact quantized_simplex P γ cross h (strict_of_volume P (fun z=>vol (by rw [z];norm_num)))
#print axioms invariant_volume_sq
#print axioms angle_arcosh
#print axioms invariant_simplex
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
