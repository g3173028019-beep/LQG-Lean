import LQG.Phenomenology.CubicalGaussWitness
import LQG.Kinematics.SpinTensorDifferential

/-! # Unprojected adjoint-holonomy times flux in cubical gauge reduction
In the multiplication-after-flux ordering of Bruno–Montani–Panno,
2609.20703v1 (44),(49),(50), contracting Ad_h E with the z smearing
replaces the inserted z generator by h⁻¹ Tz h. Both signed surface
crossings on the same regular loop give the *sum* of the left and right
insertions, whereas the vertex Gauss law gives their difference. Evaluate
both operators on an explicit admissible SU(2) link. Overall nonzero
normalizations of the flux, including κβ and i, are kept outside.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinAxis LQG.Kinematics.Graph.SpinDiff
open LQG.SpinFoam.Edge (highest)
open Real Matrix Finset
noncomputable section

def zAxis:Direction:=⟨0,0,1,by norm_num⟩
def spinTurn (t:ℝ):SU2:=curve zAxis t
def link:SU2:=⟨pairMat (3/5) (4/5),pair_mem _ _ (by norm_num [Complex.normSq_apply, Complex.div_re,Complex.div_im])⟩
def frameTurn (F:SU2) (t:ℝ):SU2:=F⁻¹*spinTurn t*F
def rotatedGenerator (F:SU2):Two:=F.valᴴ*generator zAxis*F.val

theorem frame_tangent (F:SU2) (i j:Fin 2):
    HasDerivAt (fun t=>(frameTurn F t).val i j) (rotatedGenerator F i j) 0:=
  tan_rmul (tan_lmul (curve_tangent zAxis) F.valᴴ) F.val i j

theorem mat_product_tangent {v w:ℝ→Two} {A B:Two}
    (h:∀i j,HasDerivAt (fun t=>v t i j) (A i j) 0)
    (k:∀i j,HasDerivAt (fun t=>w t i j) (B i j) 0) (i j:Fin 2):
    HasDerivAt (fun t=>(v t*w t) i j) ((A*w 0+v 0*B) i j) 0:=by
  simpa only [Matrix.mul_apply,Matrix.add_apply,←sum_add_distrib,Pi.mul_apply] using
    HasDerivAt.fun_sum (u:=univ) (fun a _=>(h i a).mul (k a j))

theorem frame_zero (F:SU2):frameTurn F 0=1:=by simp [frameTurn,spinTurn,curve_zero]

def addFluxCurve (F h:SU2) (t:ℝ):SU2:=frameTurn F t*h*frameTurn F t
def fluxSymbol (F h:SU2):ℂ:=(rotatedGenerator F*h.val+h.val*rotatedGenerator F) 0 0

theorem flux_tangent (F h:SU2):
    HasDerivAt (fun t=>(addFluxCurve F h t).val 0 0) (fluxSymbol F h) 0:=by
  have m:=mat_product_tangent (v:=fun t=>(frameTurn F t).val*h.val)
    (w:=fun t=>(frameTurn F t).val)
    (tan_rmul (frame_tangent F) h.val) (frame_tangent F) 0 0
  rw [frame_zero] at m
  change HasDerivAt _ (((rotatedGenerator F*h.val)*(1:Two)+(1*h.val)*rotatedGenerator F) 0 0) 0 at m
  change HasDerivAt (fun t:ℝ=>((frameTurn F t).val*h.val*(frameTurn F t).val) 0 0) ((rotatedGenerator F*h.val+h.val*rotatedGenerator F) 0 0) 0
  simpa only [Matrix.one_mul,Matrix.mul_one] using m

theorem magnetic_flux (n:ℕ) (F h:SU2):
    deriv (fun t=>D n (addFluxCurve F h t) 0 0) 0=
      (n:ℂ)*(h.val 0 0)^(n-1)*fluxSymbol F h:=by
  simp_rw [highest]
  have hh:=((flux_tangent F h).fun_pow n).deriv
  have he:addFluxCurve F h 0=h:=by simp [addFluxCurve,frame_zero]
  simpa only [he] using hh

theorem link_rotation_symbol:
    fluxSymbol link link-fluxSymbol 1 link= -(96/125:ℂ)*Complex.I:=by
  apply Complex.ext <;>
    norm_num [fluxSymbol,rotatedGenerator,link,zAxis,generator,pairMat,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.star_def]

theorem finite_flux_obstruction {n:ℕ} (hn:0<n):
    deriv (fun t=>D n (addFluxCurve link link t) 0 0) 0-
    deriv (fun t=>D n (addFluxCurve 1 link t) 0 0) 0=
      (n:ℂ)*(3/5:ℂ)^(n-1)*(-(96/125:ℂ)*Complex.I) ∧
    deriv (fun t=>D n (addFluxCurve link link t) 0 0) 0≠
      deriv (fun t=>D n (addFluxCurve 1 link t) 0 0) 0:=by
  rw [magnetic_flux,magnetic_flux,←mul_sub,link_rotation_symbol]
  have he:link.val 0 0=(3/5:ℂ):=rfl
  rw [he];constructor
  · rfl
  · apply sub_ne_zero.mp;rw [←mul_sub,link_rotation_symbol]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (by norm_num))) (mul_ne_zero (by norm_num) Complex.I_ne_zero)

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.finite_flux_obstruction
