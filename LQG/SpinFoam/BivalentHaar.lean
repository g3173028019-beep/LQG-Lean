import LQG.SpinFoam.CoherentConvolution
import LQG.SpinFoam.VertexNodeGauge

/-! Schur contraction with four independent normalized boundary spinors.
This keeps both magnetic columns of the rotating SU₂ element: unlike a
single coherent resolution, its two moving vectors need not coincide. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Edge
open scoped Matrix ComplexConjugate
noncomputable section

private theorem invD(n:ℕ)(g:SU2):D n g⁻¹=(D n g)ᴴ:=by
  change (Lightlike.SU2.spinRep n g⁻¹).val=_;rw [map_inv];rfl

private theorem entryD(n:ℕ)(u v:SU2):
    ((D n u)ᴴ * D n v) 0 0=herm (ray u) (ray v)^n:=by rw [←invD,←Dmul,highest,inverse_entry]

private theorem kernelD(n:ℕ)(u g v:SU2):
  ((D n u)ᴴ * D n g * D n v) 0 0=herm (ray u) (act g.val (ray v))^n:=by
  rw [Matrix.mul_assoc,←Dmul,entryD,ray_mul]

private theorem sandwich {n:ℕ}(A B:Matrix (I n) (I n) ℂ):
  (A*(Matrix.single 0 0 (1:ℂ):Matrix (I n) (I n) ℂ)*B) 0 0=A 0 0*B 0 0:=by
  simp [Matrix.mul_apply,Matrix.single,ite_and,Finset.sum_ite_irrel,ite_mul,mul_ite]

theorem two_coherent_coefficients (n:ℕ)(u v x y:SU2):
 ((n:ℂ)+1)*(∫g:SU2,herm (ray u) (act g.val (ray v))^n*conj (herm (ray x) (act g.val (ray y))^n) ∂H)=
    herm (ray u) (ray x)^n*herm (ray y) (ray v)^n:=by
  let E:Matrix (I n) (I n) ℂ:=Matrix.single 0 0 1
  let A:=D n v*E*(D n y)ᴴ
  let L:=(D n u)ᴴ;let R:=D n x
  have eval(g:SU2):herm (ray u) (act g.val (ray v))^n*conj (herm (ray x) (act g.val (ray y))^n)=
          (L*conjugate A g*R) 0 0:=by
    rw [←kernelD,←kernelD]
    have ev(M:Matrix (I n) (I n) ℂ):conj (M 0 0)=Mᴴ 0 0:=rfl
    rw [ev,←sandwich]
    simp only [L,R,conjugate,A,E,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
  have tr:A.trace=herm (ray y) (ray v)^n:=by
    rw [show A.trace=((D n y)ᴴ*(D n v*E)).trace by exact Matrix.trace_mul_comm _ _,←Matrix.mul_assoc]
    simpa [E,Matrix.trace_mul_single] using entryD n y v
  simp_rw [eval]
  change ((n:ℂ)+1)*mean (fun g=>L*conjugate A g*R) 0 0=_
  rw [mean_right R (continuous_const.matrix_mul (conjugate_continuous A)),mean_left L (conjugate_continuous A)]
  change ((n:ℂ)+1)*(L*twirl A*R) 0 0=_
  rw [twirl_diagonal,tr,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_apply]
  change ((n:ℂ)+1)*(herm (ray y) (ray v)^n/((n:ℂ)+1)*(((D n u)ᴴ*D n x) 0 0))=_
  rw [entryD];field_simp

theorem independent_spinors (n:ℕ){u v x y:Spinor}(hu:sizeSq u=1)(hv:sizeSq v=1)(hx:sizeSq x=1)(hy:sizeSq y=1):
 ((n:ℂ)+1)*(∫g:SU2,herm u (act g.val v)^n*conj (herm x (act g.val y)^n) ∂H)=
    herm u x^n*herm y v^n:=by
  simpa only [ray_lift] using two_coherent_coefficients n (lift u hu) (lift v hv) (lift x hx) (lift y hy)

#print axioms independent_spinors
end
end LQG.SpinFoam.Magnetic
